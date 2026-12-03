// SPDX-License-Identifier: AGPL-3.0-or-later
//! Aggregate facts and consuming components of an admitted temporal owner.

use super::*;
use filament_contract_model::{CheckedLiteralValue, CheckedUseLocationSlot as Slot};
use fsl_semantics::check::{AggregateKind, AggregateWindow, CheckedAggregate};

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

fn literal<'a, W: FormWork>(
    term: &'a CheckedTerm,
    work: &mut W,
) -> Result<CheckedLiteralValue<'a>, W::Error> {
    let malformed = || BareClauseRefusal::from(fault("aggregate-literal-is-admitted"));
    let CheckedTerm::Literal { value, .. } = term else {
        return Err(malformed().into());
    };
    match value.node().node() {
        quire_canonical::Node::String(text) => work.text(text)?,
        quire_canonical::Node::Object(fields) => {
            for (name, value) in fields {
                work.visit()?;
                work.text(name)?;
                let quire_canonical::Node::String(text) = value.node() else {
                    return Err(malformed().into());
                };
                work.text(text)?;
            }
        }
        _ => return Err(malformed().into()),
    }
    term.literal_read()
        .map(|read| read.value)
        .ok_or_else(|| malformed().into())
}

fn text<'a, W: FormWork>(term: &'a CheckedTerm, work: &mut W) -> Result<&'a str, W::Error> {
    match literal(term, work)? {
        CheckedLiteralValue::Text(value) => Ok(value),
        _ => Err(BareClauseRefusal::from(fault("aggregate-text-is-admitted")).into()),
    }
}

fn integer<W: FormWork>(term: &CheckedTerm, work: &mut W) -> Result<u64, W::Error> {
    match literal(term, work)? {
        CheckedLiteralValue::Integer(value) => value
            .to_u64()
            .ok_or_else(|| BareClauseRefusal::from(fault("aggregate-bound-is-admitted")).into()),
        _ => Err(BareClauseRefusal::from(fault("aggregate-integer-is-admitted")).into()),
    }
}

fn read<W: FormWork>(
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
            let level = filament_exact::Rational::new(
                numerator.to_string().parse().map_err(|_| malformed())?,
                denominator.to_string().parse().map_err(|_| malformed())?,
            )
            .map_err(|_| malformed())?;
            AggregateKind::Quantile(level)
        }
        _ => return Err(malformed().into()),
    };
    if text(member(term, "window_kind", work)?, work)? != "positions" {
        work.node(entry.node)?;
        return Err(BareClauseRefusal::Pending {
            fact: "aggregate",
            node: entry.node.clone(),
        }
        .into());
    }
    let lower = integer(member(term, "lower", work)?, work)?;
    let upper = integer(member(term, "upper", work)?, work)?;
    let min_count = integer(member(term, "min_count", work)?, work)?;
    use fsl_semantics::check::AggregateComparison as Comparison;
    let comparison = match text(member(term, "comparison", work)?, work)? {
        "<" => Comparison::Less,
        "<=" => Comparison::LessEqual,
        "=" => Comparison::Equal,
        ">=" => Comparison::GreaterEqual,
        ">" => Comparison::Greater,
        _ => return Err(malformed().into()),
    };
    Ok(CheckedAggregate {
        kind,
        window: AggregateWindow::Positions { lower, upper },
        min_count,
        comparison,
    })
}

impl BarePackage<'_> {
    /// Read one admitted position-window aggregate without inventing an allowance.
    ///
    /// # Errors
    /// The original clause selection or an aggregate window not yet projected.
    pub fn temporal_aggregate_form(
        &self,
        clause: &NodeKey,
        position: usize,
    ) -> Result<CheckedAggregate, BareClauseRefusal> {
        let node = self.temporal_clause_semantic_node(clause)?;
        let view = temporal_subject(self.package(), &node.node_id)
            .map_err(|_| fault("aggregate-clause-is-admitted"))?;
        let entry = view
            .formula_graph()
            .get(position)
            .ok_or_else(|| fault("aggregate-formula-position-is-held"))?;
        read(entry, &mut UnmeteredFairness)
    }

    /// Read an aggregate at the actual claim under the original cumulative ledger.
    ///
    /// # Errors
    /// The original selection, window projection or native allowance refusal.
    pub fn temporal_aggregate_form_for_use(
        &self,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        position: usize,
        budget: &mut NativeJoinBudget,
    ) -> Result<CheckedAggregate, BareClauseFormRefusal> {
        let root = self.temporal_use_root(claim, Slot::Formula, budget)?;
        let bodies = crate::checked_views::ClauseBodies::new(self.package(), budget)?;
        let body = bodies.body(&root.declaration, budget)?;
        let entry = body
            .formula
            .get(position)
            .ok_or_else(|| BareClauseRefusal::from(fault("aggregate-formula-position-is-held")))?;
        let locus = native_row::start(budget, "temporal_aggregate")?;
        read(entry, &mut MeteredForm { budget, locus })
    }

    /// Project an aggregate's exact threshold, value, filter or predicate.
    ///
    /// # Errors
    /// A slot not owned by the selected aggregate or the existing expression refusal.
    pub fn project_aggregate_component(
        &self,
        clause: &NodeKey,
        slot: &Slot,
    ) -> Result<BareClauseTerm, BareSelectionFailure> {
        if component(slot).is_none() {
            return Err(fault("aggregate-consuming-slot-is-selected"));
        }
        self.project_clause_term(clause, ClauseTerm::Aggregate(slot.clone()), false)?
            .ok_or_else(|| fault("aggregate-component-is-present"))
    }

    /// Project an aggregate component at its exact consuming use and original ledger.
    ///
    /// # Errors
    /// The original expression projection, consuming-use attribution or native denial.
    pub fn project_aggregate_component_for_use(
        &self,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        slot: &Slot,
        budget: &mut NativeJoinBudget,
    ) -> Result<BareClauseTerm, BareUseProjectionRefusal> {
        if component(slot).is_none() {
            return Err(fault("aggregate-consuming-slot-is-selected").into());
        }
        self.project_clause_term_for_use(claim, ClauseTerm::Aggregate(slot.clone()), budget)?
            .ok_or_else(|| fault("aggregate-component-is-present").into())
    }
}
