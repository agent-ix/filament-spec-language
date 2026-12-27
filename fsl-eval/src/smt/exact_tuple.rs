// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-315 concrete exact-numeric relation queries for FSpec FR-837 parity.

use filament_checked::model::hyper::CheckedModelRelation;
use filament_exact::{
    evaluate_integer_arithmetic, Bounds, Decimal, DecimalType, Integer, IntegerArithmetic,
    Rational, RationalDomain, Stop, StorageBudget, Value, ValueType,
};
use fsl_package_base::CheckedPackage;
use ix_trace_rs::implements;

use crate::context::EvalContext;
use crate::smt::expression::{ExactKind, Reader, Sym};
use crate::smt::query::{script_bytes, too_large};
use crate::smt::script::{Script, Term};
use crate::smt::{ExpressionLocus, Measure, Refusal, SmtEncodingLimits, SmtEncodingRefusal};
use crate::value::stop::into_stop;

/// The two exact queries for one concrete, source-checked tuple. Neither is
/// a production proof query or a certificate input.
#[derive(Debug, Eq, PartialEq)]
pub struct ExactRelationTupleQueries {
    undefined: Vec<u8>,
    false_value: Vec<u8>,
}

impl ExactRelationTupleQueries {
    /// The query is satisfiable when the checked body cannot produce a Boolean.
    pub fn undefined(&self) -> &[u8] {
        &self.undefined
    }

    /// The query is satisfiable when the body produces Boolean false.
    pub fn false_value(&self) -> &[u8] {
        &self.false_value
    }
}

/// Encode a checked package's argument-only relation on the given concrete
/// tuple. The original checked type and value are used for each argument in
/// declaration order. Reference binders may be present but cannot be read.
///
/// # Errors
///
/// Refuses an unrelated relation, an inadmissible argument, an expression
/// outside the exact fragment, or a pair that cannot be encoded within the
/// given limits. Neither query is returned on refusal or resource stop.
#[implements("FR-315-AC-64", "FR-315-AC-65", "FR-315-AC-66")]
pub fn encode_exact_relation_tuple(
    package: &CheckedPackage,
    relation: &CheckedModelRelation,
    arguments: &[Value],
    limits: &SmtEncodingLimits,
    ctx: &EvalContext<'_>,
) -> Result<ExactRelationTupleQueries, SmtEncodingRefusal> {
    let bounds = ctx.bounds();
    let storage = ctx.builder();
    bounds.poll()?;
    let root = relation.body().root();
    let refused = |form| Refusal::OutOfFragment {
        form,
        locus: ExpressionLocus {
            clause: relation.name().to_owned(),
            node: root.id().index(),
            component: None,
        },
    };
    if !package
        .checked()
        .step_relations()
        .iter()
        .any(|owned| std::ptr::eq(owned, relation))
    {
        return Err(refused("relation outside the selected checked package").into());
    }
    if arguments.len() != relation.parameters().len() {
        return Err(refused("incorrect argument count for the checked relation tuple").into());
    }
    let mut slots = Vec::new();
    for (value, (_, value_type)) in arguments.iter().zip(relation.parameters()) {
        let admits = match (value, value_type) {
            (Value::Reference(reference), ValueType::Reference(declared)) => package
                .checked()
                .scope()
                .types()
                .conforms(reference.object_type(), declared, bounds, storage)?,
            _ => value_type.admits(value, bounds, storage)?,
        };
        if !admits {
            return Err(refused("argument outside its checked tuple type").into());
        }
        if matches!(value_type, ValueType::Reference(_)) {
            slots.push(None);
        } else {
            let sym = ExactTuple::value(value, bounds, storage)?
                .ok_or_else(|| refused("argument sort outside the exact numeric tuple fragment"))?;
            slots.push(Some(sym));
        }
    }
    let mut exact = ExactTuple {
        script: Script::exact_tuple(limits.max_script_bytes, storage)?,
        limits: *limits,
        candidates: 0,
    };
    let (predicate, defined) =
        Reader::exact_tuple(relation.name(), slots, &mut exact, (bounds, storage)).boolean(root)?;
    exact.finish(predicate, defined, bounds, storage)
}

#[derive(Clone, Copy)]
pub(super) enum ExactDomain<'a> {
    Rational(&'a RationalDomain),
    Decimal(&'a DecimalType),
}

impl ExactDomain<'_> {
    pub(super) fn kind(self) -> ExactKind {
        match self {
            Self::Rational(_) => ExactKind::Rational,
            Self::Decimal(_) => ExactKind::Decimal,
        }
    }
}

pub(super) struct ExactTuple {
    script: Script,
    limits: SmtEncodingLimits,
    candidates: u64,
}

impl ExactTuple {
    pub(super) fn value(
        value: &Value,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<Sym>, Stop> {
        Ok(Some(match value {
            Value::Boolean(value) => Sym::Bool(Term::literal(*value)),
            Value::Integer(value) => Sym::Int(Term::Real(value.checked_copy(bounds, storage)?)),
            Value::Enum(member) => Sym::Int(Term::Real(Integer::from(u64::from(member.rank())))),
            Value::Rational(value) => {
                Sym::Exact(ExactKind::Rational, rational_term(value, bounds, storage)?)
            }
            Value::Decimal(value) => {
                Sym::Exact(ExactKind::Decimal, decimal_term(value, bounds, storage)?)
            }
            _ => return Ok(None),
        }))
    }

    pub(super) fn bind_result(
        &mut self,
        domain: ExactDomain<'_>,
        term: &Term,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<(Term, Term), SmtEncodingRefusal> {
        let bindings = u64::try_from(self.script.declared())
            .unwrap_or(u64::MAX)
            .saturating_add(2);
        if bindings > self.limits.max_constants {
            return Err(too_large(
                Measure::Constants,
                bindings,
                self.limits.max_constants,
            ));
        }
        let position = self.script.declared() / 2;
        let value_name = format!("v{position}");
        let domain_name = format!("d{position}");
        let value = || Term::constant(value_name.clone());
        self.script
            .define_tuple_real(&value_name, term, bounds, storage)?;
        if self.script.exceeded() {
            return Err(self.script_refusal());
        }

        let count = domain_count(domain, bounds, storage)?;
        let limit = self.limits.max_candidates;
        let total = count.and_then(|count| self.candidates.checked_add(count));
        let Some(total) = total.filter(|total| *total <= limit) else {
            return Err(too_large(
                Measure::Candidates,
                total.unwrap_or(u64::MAX),
                limit,
            ));
        };
        self.candidates = total;

        self.script.begin_tuple_binding(&domain_name, "Bool")?;
        let mut first = None;
        let mut disjunction = false;
        if !self.script.exceeded() {
            domain_members(domain, bounds, storage, |literal| {
                let equality = value().equal(literal);
                if !disjunction {
                    let Some(previous) = first.take() else {
                        first = Some(equality);
                        return Ok(true);
                    };
                    self.script.push(&["(or "])?;
                    self.script.print_tuple_term(&previous, bounds, storage)?;
                    disjunction = true;
                }
                self.script.push(&[" "])?;
                self.script.print_tuple_term(&equality, bounds, storage)?;
                Ok(!self.script.exceeded())
            })?;
            if disjunction {
                self.script.push(&[")"])?;
            } else if let Some(only) = first {
                self.script.print_tuple_term(&only, bounds, storage)?;
            } else {
                self.script.push(&["false"])?;
            }
        }
        self.script.end_tuple_binding()?;
        if self.script.exceeded() {
            return Err(self.script_refusal());
        }
        Ok((value(), Term::constant(domain_name)))
    }

    fn script_refusal(&self) -> SmtEncodingRefusal {
        script_bytes(
            self.limits.max_script_bytes.saturating_add(1),
            self.limits.max_script_bytes,
        )
    }

    fn finish(
        mut self,
        predicate: Term,
        defined: Term,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<ExactRelationTupleQueries, SmtEncodingRefusal> {
        let mut false_value = self.script.copy_prelude(storage)?;
        false_value.assert_tuple(
            &Term::all([defined.checked_copy(bounds, storage)?, !predicate]),
            bounds,
            storage,
        )?;
        self.script.assert_tuple(&(!defined), bounds, storage)?;
        if self.script.closing_command_exceeded() || false_value.closing_command_exceeded() {
            return Err(self.script_refusal());
        }
        Ok(ExactRelationTupleQueries {
            undefined: self.script.render()?,
            false_value: false_value.render()?,
        })
    }
}

fn rational_term(value: &Rational, bounds: &Bounds, storage: &StorageBudget) -> Result<Term, Stop> {
    let numerator = Term::Real(value.numerator().checked_copy(bounds, storage)?);
    if value.denominator() == &Integer::one() {
        return Ok(numerator);
    }
    let denominator = Term::Real(value.denominator().checked_copy(bounds, storage)?);
    Ok(Term::Quotient(Box::new(numerator), Box::new(denominator)))
}

fn decimal_term(value: &Decimal, bounds: &Bounds, storage: &StorageBudget) -> Result<Term, Stop> {
    rational_term(
        &value.normalized().to_rational(bounds, storage)?,
        bounds,
        storage,
    )
}

fn domain_count(
    domain: ExactDomain<'_>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<u64>, Stop> {
    let count = |lower, upper| {
        integer(IntegerArithmetic::Subtract(upper, lower), bounds, storage)
            .map(|difference| difference.to_u64().and_then(|width| width.checked_add(1)))
    };
    let (first, second) = match domain {
        ExactDomain::Rational(domain) => (
            count(domain.numerator().lower(), domain.numerator().upper())?,
            count(domain.denominator().lower(), domain.denominator().upper())?,
        ),
        ExactDomain::Decimal(domain) => (
            count(domain.lower(), domain.upper())?,
            Some(u64::from(domain.max_scale() - domain.min_scale()) + 1),
        ),
    };
    Ok(first
        .zip(second)
        .and_then(|(first, second)| first.checked_mul(second)))
}

fn domain_members(
    domain: ExactDomain<'_>,
    bounds: &Bounds,
    storage: &StorageBudget,
    mut member: impl FnMut(Term) -> Result<bool, Stop>,
) -> Result<bool, Stop> {
    match domain {
        ExactDomain::Rational(domain) => each_integer(
            domain.numerator().lower(),
            domain.numerator().upper(),
            bounds,
            storage,
            |numerator| {
                each_integer(
                    domain.denominator().lower(),
                    domain.denominator().upper(),
                    bounds,
                    storage,
                    |denominator| {
                        let rational =
                            Rational::from_parts(numerator, denominator, bounds, storage)?;
                        if rational.numerator() == numerator
                            && rational.denominator() == denominator
                        {
                            return member(rational_term(&rational, bounds, storage)?);
                        }
                        Ok(true)
                    },
                )
            },
        ),
        ExactDomain::Decimal(domain) => {
            for scale in domain.min_scale()..=domain.max_scale() {
                let complete = each_integer(
                    domain.lower(),
                    domain.upper(),
                    bounds,
                    storage,
                    |coefficient| {
                        let decimal = Decimal::from_coefficient(
                            coefficient.checked_copy(bounds, storage)?,
                            scale,
                            bounds,
                            storage,
                        )?;
                        if scale == decimal.normalized().scale().max(domain.min_scale()) {
                            return member(decimal_term(&decimal, bounds, storage)?);
                        }
                        Ok(true)
                    },
                )?;
                if !complete {
                    return Ok(false);
                }
            }
            Ok(true)
        }
    }
}

fn each_integer(
    lower: &Integer,
    upper: &Integer,
    bounds: &Bounds,
    storage: &StorageBudget,
    mut visit: impl FnMut(&Integer) -> Result<bool, Stop>,
) -> Result<bool, Stop> {
    let mut value = lower.checked_copy(bounds, storage)?;
    let one = Integer::one();
    loop {
        bounds.poll()?;
        if !visit(&value)? {
            return Ok(false);
        }
        if &value == upper {
            return Ok(true);
        }
        value = integer(IntegerArithmetic::Add(&value, &one), bounds, storage)?;
    }
}

fn integer(
    operation: IntegerArithmetic<'_>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Integer, Stop> {
    into_stop(evaluate_integer_arithmetic(
        operation, None, bounds, storage,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::{IntegerInterval, StorageClass};
    use ix_trace_rs::trace;

    #[trace("TC-900", "FR-315-AC-66")]
    #[test]
    fn wide_exact_domain_stops_at_script_limit_under_tight_builder() {
        let (bounds, roomy) = crate::test_support::context();
        let interval = |lower: i64, upper: i64| {
            IntegerInterval::construct(Integer::from(lower), Integer::from(upper), &bounds, &roomy)
                .expect("checked interval")
        };
        let domain =
            RationalDomain::construct(interval(-1024, 1024), interval(1, 2), &bounds, &roomy)
                .expect("checked exact domain");
        let storage = StorageBudget::new(StorageClass::Workspace, 4096);
        let limits = SmtEncodingLimits {
            max_script_bytes: 128,
            max_candidates: 4098,
            ..SmtEncodingLimits::default()
        };
        let mut exact = ExactTuple {
            script: Script::exact_tuple(limits.max_script_bytes, &storage)
                .expect("room for header"),
            limits,
            candidates: 0,
        };
        assert!(matches!(
            exact.bind_result(
                ExactDomain::Rational(&domain),
                &Term::Real(Integer::zero()),
                &bounds,
                &storage
            ),
            Err(SmtEncodingRefusal::Refused(Refusal::TooLarge {
                measure: Measure::ScriptBytes,
                limit: 128,
                ..
            }))
        ));
        drop(exact);
        assert_eq!(storage.live(), 0);
    }
}
