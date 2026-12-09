// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fixed source-arena construction for FSpec TC-2090 UL-I-P04.

use filament_semantic_value::temporal::{TemporalNodeId, TemporalOperator};

use crate::{OperatorInterval, TemporalFormulaForm, TemporalNodeForm, TimedUpper};

/// Apply the fixed TC2090 arena fixture before ordinary package assembly.
/// Exactly one temporal declaration must carry its six-node source shape.
pub fn tc2090_unit_with_reversed_punctual_subtrees(
    unit: &crate::ParsedUnit,
) -> Option<crate::ParsedUnit> {
    unit.tc2090_reversed_punctual_subtrees()
}

/// Place subtree B before A in the fixed TC-2090 punctual-interval fixture.
///
/// Accepts the six-node source-preorder form `always (A and B)`, where A and
/// B are each `eventually[finite timed interval] holds(...)`. The `always`
/// and conjunction carry no interval. The result retains operand order A, B,
/// every original span and both original atom expressions, but stores B at
/// arena ordinal 2 and A at ordinal 4. Every parent still precedes its children.
/// The native checker remains responsible for typing atoms and checking bounds.
///
/// Returns `None` for any other arena or operand layout. This is a fixed
/// qualification fixture, not a general form constructor or reindex API.
pub fn tc2090_reversed_punctual_subtrees(
    form: &TemporalFormulaForm,
) -> Option<TemporalFormulaForm> {
    let [TemporalNodeForm::Operator(root), TemporalNodeForm::Operator(conjunction), TemporalNodeForm::Operator(a), a_atom @ TemporalNodeForm::Holds { .. }, TemporalNodeForm::Operator(b), b_atom @ TemporalNodeForm::Holds { .. }] =
        form.nodes()
    else {
        return None;
    };
    if form.root().index() != 0
        || root.operator != TemporalOperator::Always
        || root.interval.is_some()
        || root.operands.as_slice() != [TemporalNodeId::from_index(1)]
        || conjunction.operator != TemporalOperator::And
        || conjunction.interval.is_some()
        || conjunction.operands.as_slice()
            != [TemporalNodeId::from_index(2), TemporalNodeId::from_index(4)]
        || a.operator != TemporalOperator::Eventually
        || a.operands.as_slice() != [TemporalNodeId::from_index(3)]
        || b.operator != TemporalOperator::Eventually
        || b.operands.as_slice() != [TemporalNodeId::from_index(5)]
    {
        return None;
    }
    for operator in [a, b] {
        let Some(OperatorInterval::Timed(interval)) = &operator.interval else {
            return None;
        };
        if !interval.lower_closed
            || !interval.upper_closed
            || !matches!(interval.upper, TimedUpper::Finite(_))
        {
            return None;
        }
    }
    let mut conjunction = conjunction.clone();
    conjunction.operands = vec![TemporalNodeId::from_index(4), TemporalNodeId::from_index(2)];
    let mut b = b.clone();
    b.operands = vec![TemporalNodeId::from_index(3)];
    let mut a = a.clone();
    a.operands = vec![TemporalNodeId::from_index(5)];
    Some(TemporalFormulaForm::new(
        vec![
            TemporalNodeForm::Operator(root.clone()),
            TemporalNodeForm::Operator(conjunction),
            TemporalNodeForm::Operator(b),
            b_atom.clone(),
            TemporalNodeForm::Operator(a),
            a_atom.clone(),
        ],
        TemporalNodeId::from_index(0),
    ))
}

#[cfg(test)]
mod tests {
    use fsl_foundation::SourceIdentity;
    use ix_trace_rs::trace;

    use super::tc2090_reversed_punctual_subtrees;
    use crate::{build_unit, DeclarationForm, TemporalFormulaForm, TemporalNodeForm};

    fn formula() -> TemporalFormulaForm {
        let text = "language \"ix:native\" edition \"1-draft\";\n\
            profile t = \"filament.temporal.timed/v1\";\n\
            model Config = \"example/config-version\";\n\
            temporal C using t over (c: Config::ConfigVersion) clock \"model-time\" on origin {\n\
                always (eventually[2 ms, 2 ms] holds(c.versionNumber = 0)\n\
                    and eventually[2 ms, 2 ms] holds(c.versionNumber = 2))\n\
            }";
        let context = fsl_cst::ParserContext::new();
        let parsed = fsl_cst::parse(
            &context,
            SourceIdentity::new("test", "interval-arena-order"),
            "interval.native",
            text.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
        )
        .expect("the native fixture parses");
        let unit = build_unit(&parsed).expect("the source forms build");
        let [declaration] = unit.forms() else {
            panic!("one temporal declaration");
        };
        let DeclarationForm::Temporal(clause) = declaration.form() else {
            panic!("the declaration is temporal");
        };
        clause.formula.clone()
    }

    #[test]
    #[trace("FSpec-TC-2090")]
    fn interval_arena_order_differs_from_operand_visit_order_without_moving_spans() {
        let original = formula();
        let reordered = tc2090_reversed_punctual_subtrees(&original)
            .expect("the published six-node fixture has its fixed source shape");
        let mut pending = vec![reordered.root()];
        let mut visits = Vec::new();
        while let Some(id) = pending.pop() {
            visits.push(id.index());
            if let Some(TemporalNodeForm::Operator(operator)) = reordered.node(id) {
                assert!(operator
                    .operands
                    .iter()
                    .all(|child| child.index() > id.index()));
                pending.extend(operator.operands.iter().rev().copied());
            }
        }
        assert_eq!(visits, [0, 1, 4, 5, 2, 3]);
        for (new, old) in [0, 1, 4, 5, 2, 3].into_iter().enumerate() {
            let actual = &reordered.nodes()[new];
            let expected = &original.nodes()[old];
            assert_eq!(actual.span(), expected.span());
            match (actual, expected) {
                (TemporalNodeForm::Operator(actual), TemporalNodeForm::Operator(expected)) => {
                    assert_eq!(actual.operator, expected.operator);
                    assert_eq!(actual.operator_span, expected.operator_span);
                    assert_eq!(actual.interval, expected.interval);
                }
                (TemporalNodeForm::Holds { .. }, TemporalNodeForm::Holds { .. }) => {
                    assert_eq!(actual, expected);
                }
                _ => panic!("each fixture node retains its original kind"),
            }
        }
        let punctual_sites: Vec<_> = reordered
            .iter()
            .filter_map(|(id, node)| match node {
                TemporalNodeForm::Operator(operator) => operator
                    .interval
                    .as_ref()
                    .map(|interval| (id.index(), interval.span())),
                _ => None,
            })
            .collect();
        assert_eq!(punctual_sites.len(), 2);
        assert_eq!(punctual_sites[0].0, 2);
        assert_eq!(punctual_sites[1].0, 4);
        assert!(punctual_sites[0].1.start > punctual_sites[1].1.start);
        assert!(tc2090_reversed_punctual_subtrees(&reordered).is_none());
    }
}
