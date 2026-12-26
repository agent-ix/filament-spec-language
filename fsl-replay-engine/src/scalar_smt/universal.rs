// SPDX-License-Identifier: AGPL-3.0-or-later
//! The exact FR-1065 singleton reduction for an integer-set universal.

use filament_checked::node::{Arithmetic, CheckedLiteral, NodeKind, OrderedKind, Visit};
use filament_checked::CheckedNode;
use filament_exact::{CollectionType, Integer, Outcome, Stop, Value, ValueType};
use ix_trace_rs::implements;

use super::{
    encode_term, finish_query, literal, unsupported, Comparison, EvalContext, Measure,
    OutputAdmission, Refusal, ScalarSmtEncodingRefusal, ScalarSmtOperation, ScalarSmtQuery,
    ScalarTerm, Script, SmtEncodingLimits, SmtEncodingRefusal, Sort, Term, ValueTarget,
    DEMAND_BOUNDARIES,
};

#[implements("FR-1065-AC-11")]
pub(super) fn encode(
    target: &ValueTarget<'_>,
    limits: &SmtEncodingLimits,
    owner: &mut OutputAdmission,
    ctx: &EvalContext<'_>,
) -> Result<ScalarSmtQuery, ScalarSmtEncodingRefusal> {
    let Some((graph, root)) = target.scalar_smt_source() else {
        return Err(unsupported("non-source value clause", target, 0));
    };
    let [parameter] = target.parameters() else {
        return Err(unsupported(
            "universal needs one set parameter",
            target,
            root.id().index(),
        ));
    };
    let Some(collection) = singleton_type(target) else {
        return Err(unsupported(
            "universal set type excludes a singleton",
            target,
            root.id().index(),
        ));
    };
    let NodeKind::Query {
        visit: Visit::Forall,
        slot,
        source,
        body,
        ..
    } = root.kind()
    else {
        return Err(unsupported(
            "value clause is not an unguarded universal",
            target,
            root.id().index(),
        ));
    };
    let source = root.at(*source);
    if !matches!(source.kind(), NodeKind::Local(_))
        || graph.node_key(source) != Some(&parameter.node())
    {
        return Err(unsupported(
            "universal source is not its set parameter",
            target,
            source.id().index(),
        ));
    }
    let predicate = root.at(*body);
    validate_predicate(predicate, *slot, target, ctx)?;
    if limits.max_constants < 1 {
        return Err(SmtEncodingRefusal::Refused(Refusal::TooLarge {
            measure: Measure::Constants,
            value: 1,
            limit: limits.max_constants,
            setting: Measure::Constants.setting(),
        })
        .into());
    }
    let element = Term::constant("p0".to_owned());
    let mut locals = vec![(*slot, ScalarTerm::Integer(element.clone()))];
    let ScalarTerm::Boolean(predicate_term) =
        encode_term(predicate, graph, &[], target, &mut locals, ctx, 0)?
    else {
        return Err(unsupported(
            "non-Boolean universal predicate",
            target,
            predicate.id().index(),
        ));
    };
    let mut script = Script::with_max_bytes(limits.max_script_bytes);
    script.declare("p0", Sort::Int);
    let formula = match collection.element() {
        ValueType::Int(interval) => Term::all([
            Term::Int(literal(interval.lower(), ctx)?)
                .compare(Comparison::LessOrEqual, element.clone()),
            element.compare(
                Comparison::LessOrEqual,
                Term::Int(literal(interval.upper(), ctx)?),
            ),
            !predicate_term,
        ]),
        _ => !predicate_term,
    };
    script.assert(&formula);
    finish_query(
        script,
        target,
        root.id(),
        ScalarSmtOperation::IntegerSetUniversal,
        [None; DEMAND_BOUNDARIES],
        owner,
        ctx,
    )
}

fn validate_predicate(
    predicate: CheckedNode<'_>,
    slot: usize,
    target: &ValueTarget<'_>,
    ctx: &EvalContext<'_>,
) -> Result<(), ScalarSmtEncodingRefusal> {
    let mut pending = vec![predicate];
    while let Some(node) = pending.pop() {
        ctx.bounds()
            .poll()
            .map_err(ScalarSmtEncodingRefusal::Stopped)?;
        let allowed = match node.kind() {
            NodeKind::Local(found) => *found == slot,
            NodeKind::Literal(CheckedLiteral(Value::Boolean(_) | Value::Integer(_)))
            | NodeKind::Arithmetic(
                Arithmetic::Add | Arithmetic::Subtract | Arithmetic::Multiply,
                ..,
            )
            | NodeKind::Negate(_)
            | NodeKind::Order(_, OrderedKind::Integers, ..)
            | NodeKind::Equality(..)
            | NodeKind::Connective(..)
            | NodeKind::Not(_) => true,
            _ => false,
        };
        if !allowed {
            return Err(unsupported(
                "expression outside total linear universal predicate",
                target,
                node.id().index(),
            ));
        }
        pending.extend(node.children_iter());
    }
    Ok(())
}

fn singleton_type<'a>(target: &'a ValueTarget<'_>) -> Option<&'a CollectionType> {
    let [parameter] = target.parameters() else {
        return None;
    };
    parameter
        .integer_set()
        .filter(|ty| ty.bound().is_none_or(|bound| bound.violation(1).is_none()))
}

impl ScalarSmtQuery {
    /// Materialize an SMT element as the original clause's typed singleton.
    /// Returns `None` for a foreign target, inadmissible element or operation.
    #[implements("FR-1065-AC-11")]
    pub fn singleton_witness(
        &self,
        target: &ValueTarget<'_>,
        element: Value,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<Value>, Stop> {
        if self.operation() != ScalarSmtOperation::IntegerSetUniversal
            || !self.is_for_target(target)
        {
            return Ok(None);
        }
        let Some(collection) = singleton_type(target) else {
            return Ok(None);
        };
        if !collection
            .element()
            .admits(&element, ctx.bounds(), ctx.builder())?
        {
            return Ok(None);
        }
        let _elements = ctx
            .builder()
            .reserve(filament_exact::length_amount(std::mem::size_of::<Value>()))?;
        match filament_exact::form_collection(
            collection,
            vec![element],
            ctx.bounds(),
            ctx.builder(),
        ) {
            Outcome::Completed(value) => Ok(Some(value)),
            Outcome::Stopped(stop) => Err(stop),
        }
    }

    /// Materialize the admitted singleton used by the existing native
    /// evaluator to establish that this universal's predicate is demanded.
    #[implements("FR-1065-AC-11")]
    pub fn singleton_demand(
        &self,
        target: &ValueTarget<'_>,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<Value>, Stop> {
        let zero = Integer::zero();
        let element = match singleton_type(target).map(CollectionType::element) {
            Some(ValueType::Int(interval))
                if &zero < interval.lower() || &zero > interval.upper() =>
            {
                interval.lower().checked_copy(ctx.bounds(), ctx.builder())?
            }
            _ => zero,
        };
        self.singleton_witness(target, Value::Integer(element), ctx)
    }
}
