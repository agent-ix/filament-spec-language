// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent exhaustive native oracle for authored induction qualification.

use super::*;
use filament_checked::node::Connective;
use filament_exact::{
    evaluate_integer_arithmetic, evaluate_rational_arithmetic, ArithmeticOperator, Decimal,
    Integer, IntegerArithmetic, Rational, RationalArithmetic,
};
use std::mem::size_of;
use std::sync::Arc;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeInductionCheck {
    BaseProperty,
    BaseCoverage,
    RankFloor,
    StepProperty,
    RankDescent,
}

#[derive(Debug)]
pub struct NativeInductionFinding {
    pub check: NativeInductionCheck,
    pub predecessor: Option<Value>,
    pub next: Value,
    pub stop: Option<Arc<Stop>>,
}

#[derive(Debug)]
pub enum NativeInductionQualificationRefusal {
    Domain,
    Cases,
    Stop(Stop),
    Role,
}

impl From<Stop> for NativeInductionQualificationRefusal {
    fn from(stop: Stop) -> Self {
        Self::Stop(stop)
    }
}

pub struct NativeInductionQualification {
    pub members: usize,
    pub edges: usize,
    pub failures: Vec<NativeInductionFinding>,
    _lease: filament_exact::StorageLease,
}

type Result<T> = std::result::Result<T, NativeInductionQualificationRefusal>;

impl ValueTarget<'_> {
    /// Execute the admitted native roles over the complete original finite
    /// domain and its Cartesian square without consulting solver queries.
    ///
    /// # Errors
    ///
    /// Carries resource stops, a non-exact domain, or a case allowance that
    /// cannot fund the entire qualification.
    pub fn qualify_native_exact_induction(
        &self,
        ctx: &mut EvalContext<'_>,
        max_candidates: u64,
        max_edges: u64,
        max_function_cases: u64,
    ) -> Result<NativeInductionQualification> {
        if max_function_cases == 0 {
            return Err(NativeInductionQualificationRefusal::Cases);
        }
        let obligation = self
            .induction()
            .ok_or(NativeInductionQualificationRefusal::Role)?;
        let [_, _, step, _] = self
            .induction_bodies(ctx.bounds(), ctx.builder())?
            .ok_or(NativeInductionQualificationRefusal::Role)?;
        let mut remaining = max_function_cases;
        let offset = match step {
            InductionBody::Source(root) => native_offset(
                root.id(),
                |id| Some(root.at(id).kind()),
                ctx,
                &mut remaining,
            ),
            InductionBody::Package {
                ref projection,
                root,
            } => native_offset(
                root,
                |id| projection.nodes.get(id).map(|node| &node.kind),
                ctx,
                &mut remaining,
            ),
        }?;
        let mut lease = ctx.builder().reserve(0)?;
        let members = enumerate(obligation.domain(), ctx, max_candidates, &mut lease)?;
        let edges = members
            .len()
            .checked_mul(members.len())
            .filter(|count| u64::try_from(*count).is_ok_and(|count| count <= max_edges))
            .ok_or(NativeInductionQualificationRefusal::Cases)?;
        let mut oracle = Oracle {
            evaluator: self.evaluator,
            ctx,
            remaining,
            lease,
            failures: Vec::new(),
        };
        for next in &members {
            oracle.inspect(obligation, next, &members, &offset)?;
        }
        Ok(NativeInductionQualification {
            members: members.len(),
            edges,
            failures: oracle.failures,
            _lease: oracle.lease,
        })
    }
}

fn native_offset<'a, C: Copy + 'a>(
    root: C,
    read: impl Fn(C) -> Option<&'a NodeKind<C, CheckedLiteral>>,
    ctx: &EvalContext<'_>,
    remaining: &mut u64,
) -> Result<Rational> {
    let mut held = ctx.builder().reserve(size_of::<C>() as u64)?;
    let mut pending = Vec::new();
    pending
        .try_reserve_exact(1)
        .map_err(|_| NativeInductionQualificationRefusal::Cases)?;
    pending.push(root);
    let mut inspect = |id| {
        ctx.bounds().poll()?;
        *remaining = remaining
            .checked_sub(1)
            .ok_or(NativeInductionQualificationRefusal::Cases)?;
        read(id).ok_or(NativeInductionQualificationRefusal::Role)
    };
    while let Some(id) = pending.pop() {
        match inspect(id)? {
            NodeKind::Connective(Connective::And, _, left, right) => {
                let needed = filament_exact::length_amount(pending.len().saturating_add(2))
                    .saturating_mul(size_of::<C>() as u64);
                if needed > held.bytes() {
                    held.resize(needed)?;
                    pending
                        .try_reserve_exact(2)
                        .map_err(|_| NativeInductionQualificationRefusal::Cases)?;
                }
                pending.extend([*right, *left]);
            }
            NodeKind::Equality(EqualityOperator::Equal, _, left, right) => {
                let (left, right) = (inspect(*left)?, inspect(*right)?);
                let addition = if matches!(left, NodeKind::Local(1)) {
                    right
                } else if matches!(right, NodeKind::Local(1)) {
                    left
                } else {
                    continue;
                };
                let (left, right) = match addition {
                    NodeKind::Rational {
                        operator: ArithmeticOperator::Add,
                        left,
                        right,
                        ..
                    }
                    | NodeKind::Decimal {
                        operator: ArithmeticOperator::Add,
                        left,
                        right,
                        ..
                    } => (*left, *right),
                    _ => continue,
                };
                let (left, right) = (inspect(left)?, inspect(right)?);
                let literal = if matches!(left, NodeKind::Local(0)) {
                    right
                } else if matches!(right, NodeKind::Local(0)) {
                    left
                } else {
                    continue;
                };
                if let NodeKind::Literal(CheckedLiteral(value)) = literal {
                    return magnitude(value, ctx);
                }
            }
            _ => {}
        }
    }
    Err(NativeInductionQualificationRefusal::Role)
}

fn magnitude(value: &Value, ctx: &EvalContext<'_>) -> Result<Rational> {
    let (bounds, storage) = (ctx.bounds(), ctx.builder());
    Ok(match value {
        Value::Rational(value) => value.checked_copy(bounds, storage)?,
        Value::Decimal(value) => value.normalized().to_rational(bounds, storage)?,
        _ => return Err(NativeInductionQualificationRefusal::Domain),
    })
}

fn enumerate(
    domain: &ValueType,
    ctx: &EvalContext<'_>,
    max: u64,
    lease: &mut filament_exact::StorageLease,
) -> Result<Vec<Value>> {
    let bounds = ctx.bounds();
    let storage = ctx.builder();
    let width = |low: &Integer, high: &Integer| -> Result<u64> {
        let value = crate::exact_numbers::completed(evaluate_integer_arithmetic(
            IntegerArithmetic::Subtract(high, low),
            None,
            bounds,
            storage,
        ))?;
        value
            .to_u64()
            .and_then(|width| width.checked_add(1))
            .ok_or(NativeInductionQualificationRefusal::Cases)
    };
    let candidates = match domain {
        ValueType::Rational(domain) => {
            width(domain.numerator().lower(), domain.numerator().upper())?.checked_mul(width(
                domain.denominator().lower(),
                domain.denominator().upper(),
            )?)
        }
        ValueType::Decimal(domain) => width(domain.lower(), domain.upper())?
            .checked_mul(u64::from(domain.max_scale() - domain.min_scale()) + 1),
        _ => return Err(NativeInductionQualificationRefusal::Domain),
    }
    .filter(|count| *count <= max)
    .ok_or(NativeInductionQualificationRefusal::Cases)?;
    let count =
        usize::try_from(candidates).map_err(|_| NativeInductionQualificationRefusal::Cases)?;
    lease.resize(candidates.saturating_mul(size_of::<Value>() as u64))?;
    let mut values = Vec::new();
    values
        .try_reserve_exact(count)
        .map_err(|_| NativeInductionQualificationRefusal::Cases)?;
    let mut retain = |value: Value| -> Result<()> {
        let bytes = value.checked_retained_bytes(bounds, storage)?;
        lease.resize(
            lease
                .bytes()
                .saturating_add(filament_exact::length_amount(bytes)),
        )?;
        values.push(value);
        Ok(())
    };
    match domain {
        ValueType::Rational(domain) => {
            each_integer(
                domain.numerator().lower(),
                domain.numerator().upper(),
                ctx,
                |numerator| {
                    each_integer(
                        domain.denominator().lower(),
                        domain.denominator().upper(),
                        ctx,
                        |denominator| {
                            let value =
                                Rational::from_parts(numerator, denominator, bounds, storage)?;
                            if value.numerator() == numerator && value.denominator() == denominator
                            {
                                retain(Value::Rational(value))?;
                            }
                            Ok(())
                        },
                    )
                },
            )?;
        }
        ValueType::Decimal(domain) => {
            for scale in domain.min_scale()..=domain.max_scale() {
                each_integer(domain.lower(), domain.upper(), ctx, |coefficient| {
                    let value = Decimal::from_coefficient(
                        coefficient.checked_copy(bounds, storage)?,
                        scale,
                        bounds,
                        storage,
                    )?;
                    if scale == value.normalized().scale().max(domain.min_scale()) {
                        retain(Value::Decimal(value))?;
                    }
                    Ok(())
                })?;
            }
        }
        _ => unreachable!("the finite exact family was admitted above"),
    }
    Ok(values)
}

fn each_integer(
    low: &Integer,
    high: &Integer,
    ctx: &EvalContext<'_>,
    mut visit: impl FnMut(&Integer) -> Result<()>,
) -> Result<()> {
    let (bounds, storage) = (ctx.bounds(), ctx.builder());
    let mut value = low.checked_copy(bounds, storage)?;
    loop {
        bounds.poll()?;
        visit(&value)?;
        if &value == high {
            return Ok(());
        }
        value = crate::exact_numbers::completed(evaluate_integer_arithmetic(
            IntegerArithmetic::Add(&value, &Integer::one()),
            None,
            bounds,
            storage,
        ))?;
    }
}

struct Oracle<'p, 'c, 'e> {
    evaluator: Evaluator<'p>,
    ctx: &'c mut EvalContext<'e>,
    remaining: u64,
    lease: filament_exact::StorageLease,
    failures: Vec<NativeInductionFinding>,
}

impl Oracle<'_, '_, '_> {
    fn inspect(
        &mut self,
        obligation: &InductionObligation,
        next: &Value,
        members: &[Value],
        offset: &Rational,
    ) -> Result<()> {
        use NativeInductionCheck::*;
        let unary = std::slice::from_ref(next);
        let base = self.boolean(&obligation.base, unary, BaseProperty, None, next)?;
        if base == Some(true)
            && self.boolean(&obligation.property, unary, BaseProperty, None, next)? == Some(false)
        {
            self.note(BaseProperty, None, next, None)?;
        }
        if self
            .rank(&obligation.order, unary, RankFloor, None, next)?
            .is_some_and(|rank| rank.is_negative())
        {
            self.note(RankFloor, None, next, None)?;
        }
        let mut any_predecessor = false;
        let mut first_edge_stop = None;
        let applicable = if base == Some(false) {
            let next = magnitude(next, self.ctx)?;
            Some(crate::exact_numbers::completed(
                evaluate_rational_arithmetic(
                    RationalArithmetic::Subtract(&next, offset),
                    None,
                    self.ctx.bounds(),
                    self.ctx.builder(),
                ),
            )?)
        } else {
            None
        };
        for predecessor in members {
            let bounds = self.ctx.bounds();
            let storage = self.ctx.builder();
            let pair = [
                predecessor.checked_copy(bounds, storage)?,
                next.checked_copy(bounds, storage)?,
            ];
            let position = self.failures.len();
            if self.boolean(
                &obligation.step,
                &pair,
                StepProperty,
                Some(predecessor),
                next,
            )? != Some(true)
            {
                if self
                    .failures
                    .get(position)
                    .is_some_and(|failure| failure.stop.is_some())
                    && applicable
                        .as_ref()
                        .is_some_and(|_| first_edge_stop.is_none())
                {
                    let predecessor_magnitude = magnitude(predecessor, self.ctx)?;
                    if applicable.as_ref() == Some(&predecessor_magnitude) {
                        first_edge_stop = Some(position);
                    }
                }
                continue;
            }
            any_predecessor = true;
            self.inspect_edge(obligation, predecessor, next)?;
        }
        if base == Some(false) && !any_predecessor {
            match first_edge_stop {
                Some(position) => {
                    let (bounds, storage) = (self.ctx.bounds(), self.ctx.builder());
                    let edge = &self.failures[position];
                    let predecessor = edge
                        .predecessor
                        .as_ref()
                        .map(|value| value.checked_copy(bounds, storage))
                        .transpose()?;
                    let stop = edge.stop.clone();
                    self.note(BaseCoverage, predecessor.as_ref(), next, stop)?;
                }
                None => self.note(BaseCoverage, None, next, None)?,
            }
        }
        Ok(())
    }

    fn inspect_edge(
        &mut self,
        obligation: &InductionObligation,
        predecessor: &Value,
        next: &Value,
    ) -> Result<()> {
        use NativeInductionCheck::*;
        let previous = std::slice::from_ref(predecessor);
        let after = std::slice::from_ref(next);
        let pair = Some(predecessor);
        if self.boolean(&obligation.property, previous, StepProperty, pair, next)? == Some(true)
            && self.boolean(&obligation.property, after, StepProperty, pair, next)? == Some(false)
        {
            self.note(StepProperty, pair, next, None)?;
        }
        if let Some(before) = self.rank(&obligation.order, previous, RankDescent, pair, next)? {
            if self
                .rank(&obligation.order, after, RankDescent, pair, next)?
                .is_some_and(|after| before >= after)
            {
                self.note(RankDescent, pair, next, None)?;
            }
        }
        Ok(())
    }

    fn boolean(
        &mut self,
        role: &Function,
        args: &[Value],
        check: NativeInductionCheck,
        predecessor: Option<&Value>,
        next: &Value,
    ) -> Result<Option<bool>> {
        match self.observe(role, args, check, predecessor, next)? {
            Some(Value::Boolean(value)) => Ok(Some(value)),
            None => Ok(None),
            _ => Err(NativeInductionQualificationRefusal::Role),
        }
    }

    fn rank(
        &mut self,
        role: &Function,
        args: &[Value],
        check: NativeInductionCheck,
        predecessor: Option<&Value>,
        next: &Value,
    ) -> Result<Option<Integer>> {
        match self.observe(role, args, check, predecessor, next)? {
            Some(Value::Integer(value)) => Ok(Some(value)),
            None => Ok(None),
            _ => Err(NativeInductionQualificationRefusal::Role),
        }
    }

    fn observe(
        &mut self,
        role: &Function,
        args: &[Value],
        check: NativeInductionCheck,
        predecessor: Option<&Value>,
        next: &Value,
    ) -> Result<Option<Value>> {
        self.ctx.bounds().poll()?;
        if self.remaining == 0 {
            return Err(NativeInductionQualificationRefusal::Cases);
        }
        let arguments = copy_values(args, self.ctx.bounds(), self.ctx.builder())?;
        let call = self.evaluator.call_observing_applications(
            &role.name,
            arguments,
            &ObjectEnvironment::default().with_unresolved_references(),
            self.ctx,
            ApplicationObservationOptions {
                function_case_limit: self.remaining,
            },
        );
        self.remaining = self.remaining.saturating_sub(call.function_evaluations);
        if call.function_case_limit_reached {
            return Err(NativeInductionQualificationRefusal::Cases);
        }
        let evaluation = match call.evaluation {
            Ok(evaluation) => evaluation,
            Err(CallFailure::Cancelled(cause)) => return Err(Stop::Cancelled { cause }.into()),
            Err(CallFailure::Storage { stop, .. }) => return Err(stop.into()),
            Err(_) => return Err(NativeInductionQualificationRefusal::Role),
        };
        match evaluation.outcome {
            FamilyOutcome::Evaluated(Outcome::Completed(value)) => Ok(Some(value)),
            FamilyOutcome::Evaluated(Outcome::Stopped(stop @ Stop::Semantic(_))) => {
                self.lease.resize(
                    self.lease
                        .bytes()
                        .saturating_add((size_of::<Stop>() + 2 * size_of::<usize>()) as u64),
                )?;
                self.note(check, predecessor, next, Some(Arc::new(stop)))?;
                Ok(None)
            }
            FamilyOutcome::Evaluated(Outcome::Stopped(stop)) => Err(stop.into()),
            _ => Err(NativeInductionQualificationRefusal::Role),
        }
    }

    fn note(
        &mut self,
        check: NativeInductionCheck,
        predecessor: Option<&Value>,
        next: &Value,
        stop: Option<Arc<Stop>>,
    ) -> Result<()> {
        self.lease.resize(
            self.lease
                .bytes()
                .saturating_add(2 * size_of::<NativeInductionFinding>() as u64),
        )?;
        self.failures
            .try_reserve_exact(1)
            .map_err(|_| NativeInductionQualificationRefusal::Cases)?;
        let (bounds, storage) = (self.ctx.bounds(), self.ctx.builder());
        let predecessor = predecessor
            .map(|value| value.checked_copy(bounds, storage))
            .transpose()?;
        self.failures.push(NativeInductionFinding {
            check,
            predecessor,
            next: next.checked_copy(bounds, storage)?,
            stop,
        });
        Ok(())
    }
}
