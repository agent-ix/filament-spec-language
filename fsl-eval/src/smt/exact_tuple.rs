// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-315 concrete exact-numeric relation queries for FSpec FR-837 parity.

use filament_checked::model::hyper::CheckedModelRelation;
use filament_exact::{Bounds, Decimal, Integer, Rational, Stop, StorageBudget, Value, ValueType};
use fsl_package_base::CheckedPackage;
use ix_trace_rs::implements;

use crate::context::EvalContext;
use crate::smt::exact_domain::{ExactDomain, ExactValue};
use crate::smt::expression::{ExactKind, Reader, Sym};
use crate::smt::layout::{exact_sort_of, value_terms, FieldSort};
use crate::smt::query::{script_bytes, too_large};
use crate::smt::script::{Script, Term};
use crate::smt::{ExpressionLocus, Measure, Refusal, SmtEncodingLimits, SmtEncodingRefusal};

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
    let types = package.checked().scope().types();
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
            let sym = ExactBindings::tuple_value(value, value_type, types, bounds, storage)?
                .ok_or_else(|| refused("argument sort outside the exact numeric tuple fragment"))?;
            slots.push(Some(sym));
        }
    }
    let mut exact = ExactBindings::new(
        Script::exact_tuple(limits.max_script_bytes, storage)?,
        *limits,
    );
    let (predicate, defined) =
        Reader::exact_tuple(relation.name(), slots, &mut exact, types, (bounds, storage))
            .boolean(root)?;
    exact.finish(predicate, defined, bounds, storage)
}

impl ExactDomain<'_> {
    pub(super) fn kind(self) -> ExactKind {
        match self {
            Self::Rational(_) => ExactKind::Rational,
            Self::Decimal(_) => ExactKind::Decimal,
        }
    }
}

pub(super) struct ExactBindings {
    script: Script,
    limits: SmtEncodingLimits,
    candidates: u64,
}

impl ExactBindings {
    pub(super) const fn new(script: Script, limits: SmtEncodingLimits) -> Self {
        Self {
            script,
            limits,
            candidates: 0,
        }
    }

    pub(super) fn into_script(self) -> Script {
        self.script
    }

    pub(super) fn tuple_value(
        value: &Value,
        value_type: &ValueType,
        types: &filament_semantic_value::declaration::TypeEnvironment,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<Sym>, Stop> {
        let scalar = match value {
            Value::Boolean(value) => Some(Sym::Bool(Term::literal(*value))),
            Value::Integer(value) => Some(Sym::Int(Term::real(
                value.checked_copy(bounds, storage)?,
                bounds,
                storage,
            )?)),
            Value::Enum(member) => Some(Sym::Int(Term::real(
                Integer::from(u64::from(member.rank())),
                bounds,
                storage,
            )?)),
            Value::Rational(_) | Value::Decimal(_) => {
                return Self::exact_value(value, bounds, storage)
            }
            _ => None,
        };
        if let Some(scalar) = scalar {
            return Ok(Some(scalar));
        }
        let Some(sort) = exact_sort_of(value_type, types, bounds, storage)? else {
            return Ok(None);
        };
        if matches!(
            sort,
            FieldSort::Bool | FieldSort::Int(_) | FieldSort::Exact(_)
        ) {
            return Ok(None);
        }
        let Some(terms) = value_terms(&sort, value, bounds, storage)? else {
            return Ok(None);
        };
        Ok(Some(Sym::Structured(sort, terms)))
    }

    pub(super) fn exact_value(
        value: &Value,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<Sym>, Stop> {
        Ok(match value {
            Value::Rational(value) => Some(Sym::Exact(
                ExactKind::Rational,
                rational_term(value, bounds, storage)?,
            )),
            Value::Decimal(value) => Some(Sym::Exact(
                ExactKind::Decimal,
                decimal_term(value, bounds, storage)?,
            )),
            _ => None,
        })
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
        let value = || Term::constant(value_name.clone(), bounds, storage);
        self.script
            .define_tuple_real(&value_name, term, bounds, storage)?;
        if self.script.exceeded() {
            return Err(self.script_refusal());
        }

        let count = domain.raw_candidate_count(bounds, storage)?;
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
            domain.visit_exact(bounds, storage, |member| {
                let literal = match member {
                    ExactValue::Rational(value) => rational_term(&value, bounds, storage)?,
                    ExactValue::Decimal(value) => decimal_term(&value, bounds, storage)?,
                };
                let equality = value()?.equal(literal, bounds, storage)?;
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
        Ok((value()?, Term::constant(domain_name, bounds, storage)?))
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
            &Term::all(
                [
                    defined.checked_copy(bounds, storage)?,
                    Term::not(predicate, bounds, storage)?,
                ],
                bounds,
                storage,
            )?,
            bounds,
            storage,
        )?;
        self.script
            .assert_tuple(&Term::not(defined, bounds, storage)?, bounds, storage)?;
        if self.script.closing_command_exceeded() || false_value.closing_command_exceeded() {
            return Err(self.script_refusal());
        }
        Ok(ExactRelationTupleQueries {
            undefined: self.script.render()?,
            false_value: false_value.render()?,
        })
    }
}

pub(super) fn rational_term(
    value: &Rational,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Term, Stop> {
    let numerator = Term::real(
        value.numerator().checked_copy(bounds, storage)?,
        bounds,
        storage,
    )?;
    if value.denominator() == &Integer::one() {
        return Ok(numerator);
    }
    let denominator = Term::real(
        value.denominator().checked_copy(bounds, storage)?,
        bounds,
        storage,
    )?;
    Term::quotient(numerator, denominator, bounds, storage)
}

pub(super) fn decimal_term(
    value: &Decimal,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Term, Stop> {
    rational_term(
        &value.normalized().to_rational(bounds, storage)?,
        bounds,
        storage,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::{IntegerInterval, RationalDomain, StorageClass};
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
        let mut exact = ExactBindings {
            script: Script::exact_tuple(limits.max_script_bytes, &storage)
                .expect("room for header"),
            limits,
            candidates: 0,
        };
        assert!(matches!(
            exact.bind_result(
                ExactDomain::Rational(&domain),
                &Term::real(Integer::zero(), &bounds, &storage).expect("literal admitted"),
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
