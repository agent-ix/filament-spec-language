// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked Integer induction queries. These expressions are reconstructed
//! from the admitted roles for both live checking and persisted readback.

use super::script::{Comparison, IntLiteral, Script, Sort, Term};
use super::QueryBytes;
use crate::exact_numbers::completed;
use crate::value_check::{InductionBody, ValueTarget};
use filament_checked::node::{Arithmetic, CheckedLiteral, Connective, NodeKind, OrderedKind};
use filament_exact::{
    evaluate_integer_arithmetic, Integer, IntegerArithmetic, OrderingOperator, Stop, StorageBox,
    StorageLease, Value, ValueType,
};
use filament_semantic_value::declaration::EqualityOperator;
use fsl_eval::context::EvalContext;
use fsl_eval::smt::SmtEncodingLimits;
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure};
use ix_trace_rs::implements;
use std::sync::Arc;

#[cfg(feature = "test-support")]
#[path = "induction/exact.rs"]
mod exact;
#[cfg(feature = "test-support")]
#[path = "induction/grid.rs"]
mod grid;
#[cfg(feature = "test-support")]
#[path = "induction/project.rs"]
mod project;

/// The two proof parts and the two diagnostic-only witness searches.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(usize)]
pub enum InductionQueryPart {
    /// Base, coverage and rank-floor violations.
    Base,
    /// Step-preservation and rank-descent violations.
    Step,
    /// A replayable base-property violation only.
    BaseWitness,
    /// A replayable step-property violation on a strictly descending edge.
    StepWitness,
}

/// Why an authored induction did not produce an executable query.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum InductionEncodingRefusal {
    /// Only mathematical Integer has this projection.
    #[error("induction-domain: mathematical Integer required")]
    Domain,
    /// The selected roles could not be read together.
    #[error("induction-role: missing or mismatched checked function")]
    Role,
    /// One of the named roles is outside the total linear fragment.
    #[error("induction-expression: {0}")]
    Expression(&'static str),
    /// The checked step does not give an exact unique affine predecessor.
    #[error("induction-predecessor: expected y = x + integer literal")]
    Predecessor,
    /// The caller's SMT size settings did not admit the projection.
    #[error("induction-size")]
    Size,
    /// The original mutable output owner refused query preparation.
    #[error("output admission refused: {0:?}")]
    OutputAdmission(OutputAdmissionFailure),
    /// The original work or storage owner stopped the projection.
    #[error("induction encoding stopped: {0:?}")]
    Stopped(Stop),
}

impl From<Stop> for InductionEncodingRefusal {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

/// Immutable canonical bytes for one selected checked obligation.
#[derive(Clone)]
pub struct InductionQueries {
    bytes: [StorageBox<QueryBytes>; 4],
    target: Arc<()>,
    encoding: Arc<()>,
    exact_members: Option<Arc<ExactMembers>>,
}

struct ExactMembers {
    coordinates: Vec<(Term, Value)>,
    _lease: StorageLease,
}

impl InductionQueries {
    /// Whether the candidate uses exact finite-domain coordinates for witnesses.
    pub fn has_exact_coordinates(&self) -> bool {
        self.exact_members.is_some()
    }

    /// Recover an original domain value from an exact candidate model coordinate.
    ///
    /// # Errors
    /// Returns the original caller stop for polling or copying the value.
    pub fn decode_exact_coordinate(
        &self,
        coordinate: &Integer,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<Value>, Stop> {
        let Some(members) = &self.exact_members else {
            return Ok(None);
        };
        let spelling = coordinate.to_decimal_text(ctx.bounds(), ctx.builder())?;
        for (term, value) in &members.coordinates {
            ctx.bounds().poll()?;
            if matches!(term, Term::Int(literal) if literal.as_str() == spelling.as_str()) {
                return value.checked_copy(ctx.bounds(), ctx.builder()).map(Some);
            }
        }
        Ok(None)
    }
    /// Canonical SMT-LIB bytes for a proof or witness part.
    pub fn bytes(&self, part: InductionQueryPart) -> &[u8] {
        &self.bytes[part as usize].bytes
    }

    /// Whether these bytes were reconstructed for the exact retained target.
    pub fn is_for_target(&self, target: &ValueTarget<'_>) -> bool {
        Arc::ptr_eq(&self.target, &target.scalar_smt_identity())
    }

    /// Whether two handles belong to the same encoding, even when distinct
    /// selections happen to produce identical SMT-LIB bytes.
    pub fn has_same_binding(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.encoding, &other.encoding)
    }
}

#[cfg(feature = "test-support")]
impl InductionQueries {
    /// Reproduce a producer choosing another checked obligation's proof terms
    /// while preparing a fresh encoding of this same target for a test.
    #[doc(hidden)]
    pub fn with_sibling_proof_parts_for_test(&self, sibling: &Self) -> Self {
        let mut candidate = self.clone();
        for part in [InductionQueryPart::Base, InductionQueryPart::Step] {
            candidate.bytes[part as usize] = sibling.bytes[part as usize].clone();
        }
        candidate.encoding = Arc::new(());
        candidate
    }
}

type Encoding<T> = Result<T, InductionEncodingRefusal>;

/// Rebuild all four exact queries from the checked roles under one budget.
#[implements("FR-1064-AC-12", "FR-1064-AC-13")]
pub fn encode_induction_queries(
    target: &ValueTarget<'_>,
    limits: &SmtEncodingLimits,
    owner: &mut OutputAdmission,
    ctx: &EvalContext<'_>,
) -> Encoding<InductionQueries> {
    use InductionEncodingRefusal as Refusal;
    ctx.bounds().poll()?;
    if target.induction().ok_or(Refusal::Role)?.domain() != &ValueType::Integer {
        return Err(Refusal::Domain);
    }
    if limits.max_constants < 2 {
        return Err(Refusal::Size);
    }
    let [property, base, step, rank] = target
        .induction_bodies(ctx.bounds(), ctx.builder())?
        .ok_or(Refusal::Role)?;
    let mut encoder = Encoder {
        ctx,
        remaining: limits.max_applications,
        lease: ctx.builder().reserve(0)?,
    };
    let x = Term::constant("p0");
    let y = Term::constant("p1");

    let mut step_terms = encoder
        .body(&step, &[x.clone(), y.clone()], "step")?
        .boolean("step")?;
    let offset = predecessor(&step_terms, &x, &y).ok_or(Refusal::Predecessor)?;
    let zero = Term::Int(IntLiteral::zero());
    let predecessor = x.clone().minus(Term::Int(offset.clone()));

    // The unary script declares p0 as its next value. The binary script
    // declares p0 and p1 as predecessor and next, in role order.
    let property_unary = encoder
        .body(&property, &[x.clone()], "property")?
        .boolean("property")?;
    let base = encoder.body(&base, &[x.clone()], "base")?.boolean("base")?;
    let covered = encoder
        .body(&step, &[predecessor, x.clone()], "step")?
        .boolean("step")?;
    let rank_x = encoder
        .body(&rank, &[x.clone()], "order")?
        .integer("order")?;
    let base_failure = Term::all([base.clone(), !property_unary]);
    let floor = encoder.rank_cases(rank_x.clone(), zero, RankRelation::Strict)?;
    let unary = Term::any(
        [base_failure.clone(), Term::all([!base, !covered])]
            .into_iter()
            .chain(floor),
    );
    let property_x = encoder
        .body(&property, &[x], "property")?
        .boolean("property")?;
    let property_y = encoder
        .body(&property, &[y.clone()], "property")?
        .boolean("property")?;
    let rank_y = encoder.body(&rank, &[y], "order")?.integer("order")?;
    let bad_descent = Term::any(encoder.rank_cases(
        rank_x.clone(),
        rank_y.clone(),
        RankRelation::Nondecreasing,
    )?);
    let guards = match &mut step_terms {
        Term::And(terms) => std::mem::take(terms),
        _ => vec![step_terms],
    };
    let step_failure = Term::all(guards.iter().cloned().chain([property_x, !property_y]));
    let binary = Term::any([
        step_failure.clone(),
        Term::all(guards.into_iter().chain([bad_descent])),
    ]);
    let step_witness = Term::all([
        step_failure,
        // Only an edge that decreases towards its predecessor replays.
        Term::any(encoder.rank_cases(rank_x, rank_y, RankRelation::Strict)?),
    ]);
    finish_queries(
        target,
        limits,
        owner,
        ctx,
        [unary, binary, base_failure, step_witness],
        None,
    )
}

fn finish_queries(
    target: &ValueTarget<'_>,
    limits: &SmtEncodingLimits,
    owner: &mut OutputAdmission,
    ctx: &EvalContext<'_>,
    [unary, binary, base_failure, step_witness]: [Term; 4],
    exact_members: Option<Arc<ExactMembers>>,
) -> Encoding<InductionQueries> {
    use InductionEncodingRefusal as Refusal;
    // Keep one budget for all scripts, including diagnostic searches.
    let mut remaining = limits.max_script_bytes;
    let mut print = |term: &Term, arity| -> Encoding<StorageBox<QueryBytes>> {
        ctx.bounds().poll()?;
        let mut script = Script::with_max_bytes(remaining);
        for position in 0..arity {
            script.declare(&format!("p{position}"), Sort::Int);
        }
        script.assert(term);
        if script.closing_command_exceeded() {
            return Err(Refusal::Size);
        }
        let amount = filament_exact::length_amount(script.rendered_len());
        remaining -= amount;
        let held = ctx.builder().reserve(amount)?;
        Ok(StorageBox::admitted(
            QueryBytes {
                bytes: script.render(),
                _storage: held,
            },
            ctx.bounds(),
            ctx.builder(),
        )?)
    };
    let bytes = [
        print(&unary, 1)?,
        print(&binary, 2)?,
        print(&base_failure, 1)?,
        print(&step_witness, 2)?,
    ];
    owner
        .admit_projected_nodes(4)
        .map_err(Refusal::OutputAdmission)?;
    Ok(InductionQueries {
        bytes,
        target: target.scalar_smt_identity(),
        encoding: Arc::new(()),
        exact_members,
    })
}

/// Exercise the production candidate projection without changing provider
/// admission. Qualification also needs native and independent proof checks.
///
/// # Errors
/// Returns the typed refusal or original budget stop of exact encoding.
#[cfg(feature = "test-support")]
pub fn encode_exact_induction_candidate(
    target: &ValueTarget<'_>,
    limits: &SmtEncodingLimits,
    owner: &mut OutputAdmission,
    ctx: &EvalContext<'_>,
) -> Encoding<InductionQueries> {
    use fsl_eval::smt::exact_domain::ExactDomain;
    use grid::Family;
    use InductionEncodingRefusal as Refusal;

    ctx.bounds().poll()?;
    if limits.max_constants < 2 {
        return Err(Refusal::Size);
    }
    let (family, domain) = match target.induction().ok_or(Refusal::Role)?.domain() {
        ValueType::Rational(domain) => (Family::Rational, ExactDomain::Rational(domain)),
        ValueType::Decimal(domain) => (Family::Decimal, ExactDomain::Decimal(domain)),
        _ => return Err(Refusal::Domain),
    };
    let [property, base, step, rank] = target
        .induction_bodies(ctx.bounds(), ctx.builder())?
        .ok_or(Refusal::Role)?;
    let mut encoder = Encoder {
        ctx,
        remaining: limits.max_applications,
        lease: ctx.builder().reserve(0)?,
    };
    let mut projection = project::Projection::new(family, &mut encoder, limits.max_candidates);
    projection.include_domain(domain)?;
    for (body, name) in [
        (&property, "property"),
        (&base, "base"),
        (&step, "step"),
        (&rank, "order"),
    ] {
        projection.scan(body, name)?;
    }
    let coordinates = projection.members(domain)?;
    let x = Term::constant("p0");
    let y = Term::constant("p1");
    let edge = projection.role(&step, &[x.clone(), y.clone()], "step")?;
    let offset = predecessor(&edge.value, &x, &y).ok_or(Refusal::Predecessor)?;
    let previous = x.clone().minus(Term::Int(offset.clone()));
    let unary = exact::Unary {
        domain: projection.membership(&x, &coordinates)?,
        predecessor_domain: projection.membership(&previous, &coordinates)?,
        base: projection.role(&base, &[x.clone()], "base")?,
        property: projection.role(&property, &[x.clone()], "property")?,
        coverage: projection.role(&step, &[previous, x.clone()], "step")?,
        rank: projection.role(&rank, &[x.clone()], "order")?,
    };
    let binary = exact::Binary {
        predecessor_domain: projection.membership(&x, &coordinates)?,
        next_domain: projection.membership(&y, &coordinates)?,
        edge,
        predecessor_property: projection.role(&property, &[x.clone()], "property")?,
        next_property: projection.role(&property, &[y.clone()], "property")?,
        predecessor_rank: projection.role(&rank, &[x], "order")?,
        next_rank: projection.role(&rank, &[y], "order")?,
    };
    let terms = exact::formulae(unary, binary, &mut encoder)?;
    let mut bytes = filament_exact::length_amount(coordinates.capacity())
        .saturating_mul(std::mem::size_of::<(Term, Value)>() as u64);
    for (term, value) in &coordinates {
        ctx.bounds().poll()?;
        let Term::Int(literal) = term else {
            return Err(Refusal::Domain);
        };
        bytes = bytes
            .saturating_add(filament_exact::length_amount(literal.as_str().len()))
            .saturating_add(filament_exact::length_amount(
                value.checked_retained_bytes(ctx.bounds(), ctx.builder())?,
            ));
    }
    let exact_members = Some(Arc::new(ExactMembers {
        coordinates,
        _lease: ctx.builder().reserve(bytes)?,
    }));
    finish_queries(target, limits, owner, ctx, terms, exact_members)
}

fn predecessor<'a>(term: &'a Term, x: &Term, y: &Term) -> Option<&'a IntLiteral> {
    let mut conjuncts = vec![term];
    while let Some(term) = conjuncts.pop() {
        match term {
            Term::And(terms) => conjuncts.extend(terms.iter().rev()),
            Term::Equal(left, right) => {
                let sum = if left.as_ref() == y {
                    right
                } else if right.as_ref() == y {
                    left
                } else {
                    continue;
                };
                if let Term::Add(parts) = sum.as_ref() {
                    match parts.as_slice() {
                        [parameter, Term::Int(offset)] | [Term::Int(offset), parameter]
                            if parameter == x =>
                        {
                            return Some(offset);
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }
    None
}

enum Expression {
    Boolean(Term),
    Integer(Term),
}

#[derive(Clone, Copy)]
enum RankRelation {
    Strict,
    Nondecreasing,
}

impl Expression {
    fn boolean(self, role: &'static str) -> Encoding<Term> {
        match self {
            Self::Boolean(term) => Ok(term),
            Self::Integer(_) => Err(InductionEncodingRefusal::Expression(role)),
        }
    }

    fn integer(self, role: &'static str) -> Encoding<Term> {
        match self {
            Self::Integer(term) => Ok(term),
            Self::Boolean(_) => Err(InductionEncodingRefusal::Expression(role)),
        }
    }
}

struct Encoder<'a, 'e> {
    ctx: &'a EvalContext<'e>,
    remaining: u64,
    lease: StorageLease,
}

impl Encoder<'_, '_> {
    fn visit(&mut self) -> Encoding<()> {
        self.ctx.bounds().poll()?;
        self.remaining = self
            .remaining
            .checked_sub(1)
            .ok_or(InductionEncodingRefusal::Size)?;
        self.grow_storage(256)
    }

    fn grow_storage(&mut self, bytes: u64) -> Encoding<()> {
        self.lease
            .resize(self.lease.bytes().saturating_add(bytes))?;
        Ok(())
    }

    fn admit_copies<'t>(&mut self, terms: impl IntoIterator<Item = &'t Term>) -> Encoding<()> {
        let mut pending: Vec<_> = terms.into_iter().collect();
        while let Some(term) = pending.pop() {
            self.visit()?;
            match term {
                Term::Int(literal) | Term::Scale(literal, _) | Term::Modulo(_, literal) => {
                    self.grow_storage(filament_exact::length_amount(literal.as_str().len()))?;
                }
                _ => {}
            }
            pending.extend(term.operands());
        }
        Ok(())
    }

    fn body(
        &mut self,
        body: &InductionBody<'_>,
        locals: &[Term],
        role: &'static str,
    ) -> Encoding<Expression> {
        match body {
            InductionBody::Source(root) => {
                self.term(root.id(), |node| Some(root.at(node).kind()), locals, role)
            }
            InductionBody::Package { projection, root } => self.term(
                *root,
                |node| projection.nodes.get(node).map(|node| &node.kind),
                locals,
                role,
            ),
        }
    }

    fn term<'a, C: Copy + 'a>(
        &mut self,
        root: C,
        kind: impl Fn(C) -> Option<&'a NodeKind<C, CheckedLiteral>>,
        locals: &[Term],
        role: &'static str,
    ) -> Encoding<Expression> {
        let fail = || InductionEncodingRefusal::Expression(role);
        let mut pending = vec![(root, false)];
        let mut values = Vec::new();
        while let Some((id, exit)) = pending.pop() {
            let node = kind(id).ok_or_else(fail)?;
            if exit {
                let value = self.combine(node, &mut values, role)?;
                values.push(value);
                continue;
            }
            self.visit()?;
            let kids = match node {
                NodeKind::Literal(CheckedLiteral(Value::Boolean(value))) => {
                    values.push(Expression::Boolean(Term::literal(*value)));
                    continue;
                }
                NodeKind::Literal(CheckedLiteral(Value::Integer(value))) => {
                    values.push(Expression::Integer(self.int(value)?));
                    continue;
                }
                NodeKind::Local(slot) => {
                    let local = locals.get(*slot).ok_or_else(fail)?;
                    self.admit_copies([local])?;
                    values.push(Expression::Integer(local.clone()));
                    continue;
                }
                NodeKind::Negate(x) => {
                    // A source negative literal is a checked unary minus over
                    // its literal magnitude, including in the predecessor.
                    if let Some(NodeKind::Literal(CheckedLiteral(Value::Integer(magnitude)))) =
                        kind(*x)
                    {
                        self.visit()?;
                        let negated = self
                            .arithmetic(IntegerArithmetic::Subtract(&Integer::zero(), magnitude))?;
                        values.push(Expression::Integer(self.int(&negated)?));
                        continue;
                    }
                    [Some(*x), None, None]
                }
                NodeKind::Not(x) => [Some(*x), None, None],
                NodeKind::Arithmetic(_, x, y)
                | NodeKind::Equality(_, _, x, y)
                | NodeKind::Order(_, OrderedKind::Integers, x, y)
                | NodeKind::Connective(_, _, x, y) => [Some(*x), Some(*y), None],
                NodeKind::If {
                    condition,
                    then,
                    otherwise,
                } => [Some(*condition), Some(*then), Some(*otherwise)],
                _ => return Err(fail()),
            };
            pending.push((id, true));
            pending.extend(kids.into_iter().rev().flatten().map(|kid| (kid, false)));
        }
        match values.pop() {
            Some(value) if values.is_empty() => Ok(value),
            _ => Err(fail()),
        }
    }

    fn combine<C>(
        &mut self,
        node: &NodeKind<C, CheckedLiteral>,
        values: &mut Vec<Expression>,
        role: &'static str,
    ) -> Encoding<Expression> {
        use Expression::{Boolean, Integer};
        let fail = || InductionEncodingRefusal::Expression(role);
        let mut operand = || values.pop().ok_or_else(fail);
        Ok(match node {
            NodeKind::Negate(_) => Integer(operand()?.integer(role)?.negated()),
            NodeKind::Not(_) => Boolean(!operand()?.boolean(role)?),
            NodeKind::Arithmetic(operator, ..) => {
                let right = operand()?.integer(role)?;
                let left = operand()?.integer(role)?;
                Integer(match operator {
                    Arithmetic::Add => left.plus(right),
                    Arithmetic::Subtract => left.minus(right),
                    Arithmetic::Multiply => left.times(right).ok_or_else(fail)?,
                })
            }
            NodeKind::Equality(operator, ..) => {
                let right = operand()?;
                let left = operand()?;
                let equality = match (left, right) {
                    (Integer(left), Integer(right)) => self.equal(left, right)?,
                    (Boolean(left), Boolean(right)) => left.equal(right),
                    _ => return Err(fail()),
                };
                Boolean(match operator {
                    EqualityOperator::Equal => equality,
                    EqualityOperator::NotEqual => !equality,
                })
            }
            NodeKind::Order(operator, OrderedKind::Integers, ..) => {
                let right = operand()?.integer(role)?;
                let left = operand()?.integer(role)?;
                Boolean(match operator {
                    OrderingOperator::Less => self.compare(left, right, true)?,
                    OrderingOperator::LessOrEqual => self.compare(left, right, false)?,
                    OrderingOperator::Greater => self.compare(right, left, true)?,
                    OrderingOperator::GreaterOrEqual => self.compare(right, left, false)?,
                })
            }
            NodeKind::Connective(connective, ..) => {
                let right = operand()?.boolean(role)?;
                let left = operand()?.boolean(role)?;
                Boolean(match connective {
                    Connective::And => Term::all([left, right]),
                    Connective::Or => Term::any([left, right]),
                    Connective::Implies => left.implies(right),
                })
            }
            NodeKind::If { .. } => {
                let otherwise = operand()?;
                let then = operand()?;
                let condition = operand()?.boolean(role)?;
                match (then, otherwise) {
                    (Integer(then), Integer(otherwise)) => {
                        Integer(condition.select(then, otherwise))
                    }
                    (Boolean(then), Boolean(otherwise)) => {
                        Boolean(condition.select(then, otherwise))
                    }
                    _ => return Err(fail()),
                }
            }
            _ => return Err(fail()),
        })
    }

    fn int(&mut self, value: &Integer) -> Encoding<Term> {
        let literal = IntLiteral::of(value, self.ctx.bounds(), self.ctx.builder())?;
        self.grow_storage(filament_exact::length_amount(literal.as_str().len()))?;
        Ok(Term::Int(literal))
    }

    fn arithmetic(&self, operation: IntegerArithmetic<'_>) -> Encoding<Integer> {
        Ok(completed(evaluate_integer_arithmetic(
            operation,
            None,
            self.ctx.bounds(),
            self.ctx.builder(),
        ))?)
    }

    /// A single parameter plus a constant. Only a linear term in this
    /// exact fragment is rewritten; others retain their full structure.
    fn offset<'t>(&self, term: &'t Term) -> Encoding<Option<(Option<&'t str>, Integer)>> {
        // The iterative walk preserves the application order without relying
        // on the source expression's depth for the native call stack.
        let mut current = term;
        let mut shifts = Vec::new();
        let variable = loop {
            self.ctx.bounds().poll()?;
            match current {
                Term::Const(variable) => break Some(variable.as_str()),
                Term::Int(value) => {
                    shifts.push((value, true));
                    break None;
                }
                Term::Add(parts) => match parts.as_slice() {
                    [left, Term::Int(right)] | [Term::Int(right), left] => {
                        shifts.push((right, true));
                        current = left;
                    }
                    _ => return Ok(None),
                },
                Term::Subtract(left, right) => {
                    let Term::Int(right) = right.as_ref() else {
                        return Ok(None);
                    };
                    shifts.push((right, false));
                    current = left;
                }
                _ => return Ok(None),
            }
        };
        let mut value = Integer::zero();
        for (shift, add) in shifts.into_iter().rev() {
            let shift =
                Integer::parse_canonical(shift.as_str(), self.ctx.bounds(), self.ctx.builder())?;
            value = self.arithmetic(if add {
                IntegerArithmetic::Add(&value, &shift)
            } else {
                IntegerArithmetic::Subtract(&value, &shift)
            })?;
        }
        Ok(Some((variable, value)))
    }

    fn equal(&self, left: Term, right: Term) -> Encoding<Term> {
        if let (Some((left, l)), Some((right, r))) = (self.offset(&left)?, self.offset(&right)?) {
            if left == right {
                return Ok(Term::truth(l == r));
            }
        }
        Ok(left.equal(right))
    }

    fn compare(&mut self, left: Term, right: Term, strict: bool) -> Encoding<Term> {
        let le = Comparison::LessOrEqual;
        let one = Integer::one();
        if let (Some((left_symbol, l)), Some((right_symbol, r))) =
            (self.offset(&left)?, self.offset(&right)?)
        {
            let r = if strict {
                self.arithmetic(IntegerArithmetic::Subtract(&r, &one))?
            } else {
                r
            };
            return match (left_symbol, right_symbol) {
                (Some(left), None) => Ok(Term::constant(left).compare(
                    le,
                    self.int(&self.arithmetic(IntegerArithmetic::Subtract(&r, &l))?)?,
                )),
                (None, Some(right)) => Ok(self
                    .int(&self.arithmetic(IntegerArithmetic::Subtract(&l, &r))?)?
                    .compare(le, Term::constant(right))),
                (None, None) => Ok(self.int(&l)?.compare(le, self.int(&r)?)),
                (Some(left), Some(right)) if left == right => {
                    Ok(self.int(&l)?.compare(le, self.int(&r)?))
                }
                _ => Ok(if strict {
                    left.plus(self.int(&one)?).compare(le, right)
                } else {
                    left.compare(le, right)
                }),
            };
        }
        Ok(if strict {
            left.plus(self.int(&one)?).compare(le, right)
        } else {
            left.compare(le, right)
        })
    }

    /// Distribute rank conditionals into a guarded disjunction without
    /// eliminating any guard or branch. Meter every resulting branch.
    fn rank_cases(
        &mut self,
        left: Term,
        right: Term,
        relation: RankRelation,
    ) -> Encoding<Vec<Term>> {
        let mut pending = vec![(left, right, Vec::<Term>::new())];
        let mut arms = Vec::new();
        while let Some((mut left, mut right, mut guards)) = pending.pop() {
            self.visit()?;
            if let Term::If(condition, yes, no) = &mut left {
                let (condition, yes, no) = (condition.take(), yes.take(), no.take());
                self.admit_copies(guards.iter().chain([&condition, &right]))?;
                let mut otherwise = guards.clone();
                otherwise.push(!condition.clone());
                guards.push(condition);
                pending.push((no, right.clone(), otherwise));
                pending.push((yes, right, guards));
            } else if let Term::If(condition, yes, no) = &mut right {
                let (condition, yes, no) = (condition.take(), yes.take(), no.take());
                self.admit_copies(guards.iter().chain([&condition, &left]))?;
                let mut otherwise = guards.clone();
                otherwise.push(!condition.clone());
                guards.push(condition);
                pending.push((left.clone(), no, otherwise));
                pending.push((left, yes, guards));
            } else {
                guards.push(match relation {
                    RankRelation::Strict => self.compare(left, right, true)?,
                    RankRelation::Nondecreasing => self.compare(right, left, false)?,
                });
                arms.push(Term::all(guards));
            }
        }
        Ok(arms)
    }
}
