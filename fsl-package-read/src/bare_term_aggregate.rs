// SPDX-License-Identifier: AGPL-3.0-or-later
//! Aggregate facts and consuming components of an admitted temporal owner.

use super::*;
use filament_checked::model::temporal::{AggregateKind, AggregateWindow, CheckedAggregate};
use filament_contract_model::{CheckedLiteralValue, CheckedUseLocationSlot as Slot};
use filament_contract_model::CheckedTerm;
use filament_exact::NodeKey;

#[implements("FR-531-AC-76", "FR-531-AC-77")]
pub(super) fn component(slot: &Slot) -> Option<(usize, &'static str)> {
    let (ordinal, name) = match slot {
        Slot::AggregateThreshold { formula_ordinal } => (*formula_ordinal, "threshold"),
        Slot::AggregateValue { formula_ordinal } => (*formula_ordinal, "value"),
        Slot::AggregateFilter { formula_ordinal } => (*formula_ordinal, "filter"),
        Slot::AggregatePredicate { formula_ordinal } => (*formula_ordinal, "predicate"),
        _ => return None,
    };
    Some((usize::try_from(ordinal).ok()?, name))
}

#[implements("FR-531-AC-76", "FR-531-AC-77")]
fn member<'a, W: FormWork>(
    term: &'a CheckedTerm,
    name: &str,
    work: &mut W,
) -> Result<&'a CheckedTerm, W::Error> {
    let malformed = || BareClauseRefusal::from(fault("aggregate-binding-is-admitted"));
    let CheckedTerm::Aggregate { members, .. } = term else {
        return Err(malformed().into());
    };
    for member in members {
        work.visit()?;
        if let CheckedTerm::Binding {
            name: found, value, ..
        } = member
        {
            if found.as_ref() == name {
                return Ok(value);
            }
        }
    }
    Err(malformed().into())
}

#[implements("FR-531-AC-76", "FR-531-AC-77")]
fn literal<'a, W: FormWork>(
    term: &'a CheckedTerm,
    work: &mut W,
) -> Result<CheckedLiteralValue<'a>, W::Error> {
    let malformed = || BareClauseRefusal::from(fault("aggregate-literal-is-admitted"));
    let CheckedTerm::Literal { value, .. } = term else {
        return Err(malformed().into());
    };
    match value.node().node() {
        filament_canonical::Node::String(text) => work.text(text)?,
        filament_canonical::Node::Object(fields) => {
            for (name, value) in fields {
                work.visit()?;
                work.text(name)?;
                let filament_canonical::Node::String(text) = value.node() else {
                    return Err(malformed().into());
                };
                work.text(text)?;
            }
        }
        _ => return Err(malformed().into()),
    }
    let (bounds, storage) = work.exact();
    term.literal_read(bounds, storage)
        .map_err(BareClauseRefusal::Stopped)?
        .map(|read| read.value)
        .ok_or_else(|| malformed().into())
}

#[implements("FR-531-AC-76", "FR-531-AC-77")]
fn text<'a, W: FormWork>(term: &'a CheckedTerm, work: &mut W) -> Result<&'a str, W::Error> {
    match literal(term, work)? {
        CheckedLiteralValue::Text(value) => Ok(value),
        _ => Err(BareClauseRefusal::from(fault("aggregate-text-is-admitted")).into()),
    }
}

#[implements("FR-531-AC-76", "FR-531-AC-77")]
fn integer<W: FormWork>(term: &CheckedTerm, work: &mut W) -> Result<u64, W::Error> {
    match literal(term, work)? {
        CheckedLiteralValue::Integer(value) => value
            .to_u64()
            .ok_or_else(|| BareClauseRefusal::from(fault("aggregate-bound-is-admitted")).into()),
        _ => Err(BareClauseRefusal::from(fault("aggregate-integer-is-admitted")).into()),
    }
}

/// A `duration` window: both bounds are quantity literals of one unit node,
/// the unit the checked window was normalized to (FR-194-AC-13).
#[implements("FR-194-AC-13")]
fn duration_window<W: FormWork>(
    package: &BarePackage<'_>,
    term: &CheckedTerm,
    work: &mut W,
) -> Result<AggregateWindow, W::Error> {
    let malformed = || BareClauseRefusal::from(fault("aggregate-duration-is-admitted"));
    let bound = |name: &str, work: &mut W| -> Result<_, W::Error> {
        let term = member(term, name, work)?;
        literal(term, work)?;
        let (bounds, storage) = work.exact();
        let stopped = |stop| BareClauseRefusal::Stopped(stop);
        let read = term
            .literal_read(bounds, storage)
            .map_err(stopped)?
            .ok_or_else(malformed)?;
        let CheckedLiteralValue::Rational {
            numerator,
            denominator,
        } = read.value
        else {
            return Err(malformed().into());
        };
        let value = crate::exact::ratio(&numerator, &denominator, bounds, storage)
            .map_err(stopped)?
            .ok_or_else(malformed)?;
        let unit = package
            .node_key(read.type_id, bounds, storage)
            .map_err(stopped)?
            .ok_or_else(malformed)?;
        Ok((value, unit))
    };
    let (lower, unit) = bound("lower", work)?;
    let (upper, upper_unit) = bound("upper", work)?;
    let (bounds, storage) = work.exact();
    let reversed = crate::exact::completed(filament_exact::order_numbers(
        filament_exact::OrderingOperator::Greater,
        filament_exact::OrderedOperands::Rationals(&lower, &upper),
        bounds,
        storage,
    ))
    .map_err(BareClauseRefusal::Stopped)?;
    if unit != upper_unit || reversed {
        return Err(malformed().into());
    }
    Ok(AggregateWindow::Duration(Box::new(
        fsl_semantics::check::package_duration_window(lower, upper, unit),
    )))
}

#[implements("FR-531-AC-76", "FR-531-AC-77")]
pub(super) fn read<W: FormWork>(
    package: &BarePackage<'_>,
    entry: &crate::checked_views::FormulaNodeUse<'_>,
    work: &mut W,
) -> Result<CheckedAggregate, W::Error> {
    let malformed = || BareClauseRefusal::from(fault("aggregate-form-is-admitted"));
    let term = entry.aggregate.ok_or_else(malformed)?;
    let kind = match text(member(term, "kind", work)?, work)? {
        "count" => AggregateKind::Count,
        "sum" => AggregateKind::Sum,
        "min" => AggregateKind::Min,
        "max" => AggregateKind::Max,
        "fraction" => AggregateKind::Fraction,
        "quantile" => {
            let CheckedLiteralValue::Rational {
                numerator,
                denominator,
            } = literal(member(term, "q", work)?, work)?
            else {
                return Err(malformed().into());
            };
            let (bounds, storage) = work.exact();
            let level = crate::exact::ratio(&numerator, &denominator, bounds, storage)
                .map_err(BareClauseRefusal::Stopped)?
                .ok_or_else(malformed)?;
            AggregateKind::Quantile(level)
        }
        _ => return Err(malformed().into()),
    };
    let window = match text(member(term, "window_kind", work)?, work)? {
        "positions" => AggregateWindow::Positions {
            lower: integer(member(term, "lower", work)?, work)?,
            upper: integer(member(term, "upper", work)?, work)?,
        },
        "duration" => duration_window(package, term, work)?,
        _ => return Err(malformed().into()),
    };
    let min_count = integer(member(term, "min_count", work)?, work)?;
    use filament_checked::model::task::ClockOp as Comparison;
    let comparison = match text(member(term, "comparison", work)?, work)? {
        "<" => Comparison::Less,
        "<=" => Comparison::LessOrEqual,
        "=" => Comparison::Equal,
        ">=" => Comparison::GreaterOrEqual,
        ">" => Comparison::Greater,
        _ => return Err(malformed().into()),
    };
    Ok(fsl_semantics::check::package_aggregate(
        kind, window, min_count, comparison,
    ))
}

impl BarePackage<'_> {
    /// Project an aggregate's exact threshold, value, filter or predicate.
    /// An absent optional filter remains `None`.
    ///
    /// # Errors
    /// A slot not owned by the selected aggregate or the existing expression refusal.
    #[implements("FR-531-AC-76", "FR-531-AC-77")]
    pub fn project_aggregate_component(
        &self,
        clause: &NodeKey,
        slot: &Slot,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Option<BareClauseTerm>, BareSelectionFailure> {
        if component(slot).is_none() {
            return Err(fault("aggregate-consuming-slot-is-selected"));
        }
        self.project_clause_term(clause, ClauseTerm::Aggregate(*slot), false, bounds, storage)
    }

    /// Project an aggregate component at its exact consuming use and original ledger.
    /// An absent optional filter remains `None`.
    ///
    /// # Errors
    /// The original expression projection, consuming-use attribution or native denial.
    #[implements("FR-531-AC-76", "FR-531-AC-77")]
    pub fn project_aggregate_component_for_use(
        &self,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        slot: &Slot,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Option<BareClauseTerm>, BareUseProjectionRefusal> {
        if component(slot).is_none() {
            return Err(fault("aggregate-consuming-slot-is-selected").into());
        }
        self.project_clause_term_for_use(claim, ClauseTerm::Aggregate(*slot), bounds, storage)
    }
}
