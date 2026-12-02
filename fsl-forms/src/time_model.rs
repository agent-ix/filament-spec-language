// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-393: the S2 build of a state model's timed members, `time`,
//! `time invariant` and `urgent` (FSpec shared grammar `time-decl`,
//! `time-invariant`, `clock-bound` and `urgent-decl`).
//!
//! These forms select no meaning, the same contract `value`'s productions
//! keep (FR-091): the model alias, the unit and every operation stay spelled
//! and spanned. Uniqueness of the time source, the unit's dimension, clock
//! typing and a constant's sign are S3's checks (FR-230). The forms are built
//! under every facet selection, none included.

use fsl_cst::{CstNode, LosslessCst, Production, TokenKind};
use ix_trace_rs::implements;

use super::dispatch::{Construct, FormsRefusal};
use super::syntax::{
    ClockBoundForm, DeclarationForm, DeclaredName, ExpressionForm, QuantifiedClockBoundForm,
    TimeInvariantBoundForm, TimeInvariantForm, TimeSourceForm, TimeSourceSyntax, UrgentForm,
    UrgentTarget,
};
use super::value::{
    expression, has_token, items, name_form, nodes_of, only, production_node, quantity_form, text,
    tokens_of, unexpected, Item,
};

/// A declaration headed `time`: the `TimeInvariant` production when `time`
/// is followed by `invariant`, else the `TimeDeclaration` production. The
/// grammar gives the `Declaration` node exactly one of the two, so the
/// selection reads the node S1 built, not the tokens again.
pub(crate) fn time_member(construct: Construct<'_>) -> Result<DeclarationForm, FormsRefusal> {
    let node = production_node(construct)?;
    match node.production() {
        Production::TimeInvariant => time_invariant(construct.cst, node),
        Production::TimeDeclaration => time_declaration(construct.cst, node),
        _ => Err(unexpected(node)),
    }
}

/// `time Model (dense | tick O period p) unit u;`.
#[implements("FSpec-FR-415-AC-29", "FSpec-FR-415-AC-30", "FSpec-FR-415-AC-31")]
fn time_declaration(cst: &LosslessCst, node: &CstNode) -> Result<DeclarationForm, FormsRefusal> {
    let declaration_items = items(cst, node);
    // `time Model[::Owner] dense ...` or `time Model[::Owner] tick ...`:
    // contextual source words remain identifiers, so the source kind is the
    // third direct identifier. The selected model is the first qualified
    // name, with an optional second segment naming its timed-root owner.
    let word = declaration_items.iter().find_map(|item| match item {
        Item::Token(token)
            if token.kind() == TokenKind::Identifier
                && matches!(token.spelling(), b"dense" | b"tick") =>
        {
            Some(*token)
        }
        Item::Token(_) | Item::Node(_) => None,
    });
    let Some((word, model_node)) = word.zip(
        nodes_of(&declaration_items, Production::QualifiedName)
            .first()
            .copied(),
    ) else {
        return Err(unexpected(node));
    };
    let model_form = name_form(cst, model_node)?;
    let model_segments = model_form.segments.as_ref();
    let (Some(alias), owner_name) = (model_segments.first(), model_segments.get(1)) else {
        return Err(unexpected(model_node));
    };
    if model_segments.len() > 2 {
        return Err(unexpected(model_node));
    }
    let model_tokens = tokens_of(&items(cst, model_node), TokenKind::Identifier);
    let owner = owner_name.map(|name| DeclaredName {
        name: name.clone(),
        span: model_tokens
            .get(1)
            .map_or(model_node.span(), |token| token.span()),
    });
    let names = nodes_of(&declaration_items, Production::QualifiedName);
    let (source, unit) = if word.spelling() == b"tick" {
        let [_, operation, unit] = names[..] else {
            return Err(unexpected(node));
        };
        let period = only(&declaration_items, Production::QuantityLiteral, node)?;
        (
            TimeSourceSyntax::Tick {
                operation: name_form(cst, operation)?,
                period: Box::new(quantity_form(cst, period)?),
            },
            unit,
        )
    } else if word.spelling() == b"dense" {
        let [_, unit] = names[..] else {
            return Err(unexpected(node));
        };
        (TimeSourceSyntax::Dense, unit)
    } else {
        return Err(unexpected(node));
    };
    Ok(DeclarationForm::TimeSource(Box::new(TimeSourceForm {
        model: DeclaredName {
            name: alias.clone(),
            span: model_tokens
                .first()
                .map_or(model_node.span(), |token| token.span()),
        },
        owner,
        source,
        unit: name_form(cst, unit)?,
        span: node.span(),
    })))
}

/// `time invariant Name when { P } { bound (and bound)* }`.
fn time_invariant(cst: &LosslessCst, node: &CstNode) -> Result<DeclarationForm, FormsRefusal> {
    let declaration_items = items(cst, node);
    // `time` is a contextual word, so the declared name is the second
    // identifier token.
    let Some(name) = tokens_of(&declaration_items, TokenKind::Identifier)
        .get(1)
        .copied()
    else {
        return Err(unexpected(node));
    };
    let bounds = declaration_items
        .iter()
        .filter_map(|item| match item {
            Item::Node(node)
                if matches!(
                    node.production(),
                    Production::ClockBound | Production::QuantifiedClockBound
                ) =>
            {
                Some(node)
            }
            _ => None,
        })
        .map(|bound| match bound.production() {
            Production::ClockBound => clock_bound(cst, bound).map(TimeInvariantBoundForm::Clock),
            Production::QuantifiedClockBound => {
                quantified_clock_bound(cst, bound).map(TimeInvariantBoundForm::Quantified)
            }
            _ => Err(unexpected(bound)),
        })
        .collect::<Result<_, _>>()?;
    Ok(DeclarationForm::TimeInvariant(Box::new(
        TimeInvariantForm {
            name: DeclaredName {
                name: text(name, node)?,
                span: name.span(),
            },
            guard: block_expression(cst, only(&declaration_items, Production::Block, node)?)?,
            bounds,
            span: node.span(),
        },
    )))
}

/// `clock (< | <=) quantity`.
fn clock_bound(cst: &LosslessCst, node: &CstNode) -> Result<ClockBoundForm, FormsRefusal> {
    let bound_items = items(cst, node);
    let strict = match bound_items.as_slice() {
        [Item::Node(_), Item::Token(operator), Item::Node(_)] => match operator.spelling() {
            b"<" => true,
            b"<=" => false,
            _ => return Err(unexpected(node)),
        },
        _ => return Err(unexpected(node)),
    };
    let (clock, spans) = expression(cst, only(&bound_items, Production::Postfix, node)?)?;
    Ok(ClockBoundForm {
        clock: ExpressionForm {
            expression: clock,
            spans,
        },
        strict,
        bound: quantity_form(cst, only(&bound_items, Production::QuantityLiteral, node)?)?,
        span: node.span(),
    })
}

fn quantified_clock_bound(
    cst: &LosslessCst,
    node: &CstNode,
) -> Result<QuantifiedClockBoundForm, FormsRefusal> {
    let bound_items = items(cst, node);
    let Some(binder) = tokens_of(&bound_items, TokenKind::Identifier)
        .first()
        .copied()
    else {
        return Err(unexpected(node));
    };
    let quantifier = if has_token(&bound_items, b"forall") {
        super::hyper_clause::QuantifierKind::Forall
    } else if has_token(&bound_items, b"exists") {
        super::hyper_clause::QuantifierKind::Exists
    } else {
        return Err(unexpected(node));
    };
    let strict = bound_items
        .iter()
        .filter_map(|item| match item {
            Item::Token(token) if token.spelling() == b"<" => Some(true),
            Item::Token(token) if token.spelling() == b"<=" => Some(false),
            _ => None,
        })
        .next_back()
        .ok_or_else(|| unexpected(node))?;
    let (collection, collection_spans) =
        expression(cst, only(&bound_items, Production::Expression, node)?)?;
    let (clock, clock_spans) = expression(cst, only(&bound_items, Production::Postfix, node)?)?;
    Ok(QuantifiedClockBoundForm {
        quantifier,
        binder: DeclaredName {
            name: text(binder, node)?,
            span: binder.span(),
        },
        collection: ExpressionForm {
            expression: collection,
            spans: collection_spans,
        },
        clock: ExpressionForm {
            expression: clock,
            spans: clock_spans,
        },
        strict,
        bound: quantity_form(cst, only(&bound_items, Production::QuantityLiteral, node)?)?,
        span: node.span(),
    })
}

/// `urgent Name (when { P } | O);`.
pub(crate) fn urgent_declaration(
    construct: Construct<'_>,
) -> Result<DeclarationForm, FormsRefusal> {
    let cst = construct.cst;
    let node = production_node(construct)?;
    let declaration_items = items(cst, node);
    // `urgent` is a contextual word, so the declared name is the second
    // identifier token.
    let Some(name) = tokens_of(&declaration_items, TokenKind::Identifier)
        .get(1)
        .copied()
    else {
        return Err(unexpected(node));
    };
    let target = match (
        &nodes_of(&declaration_items, Production::Block)[..],
        &nodes_of(&declaration_items, Production::QualifiedName)[..],
    ) {
        ([block], []) => UrgentTarget::When(block_expression(cst, block)?),
        ([], [operation]) => UrgentTarget::Operation(name_form(cst, operation)?),
        _ => return Err(unexpected(node)),
    };
    Ok(DeclarationForm::Urgent(Box::new(UrgentForm {
        name: DeclaredName {
            name: text(name, node)?,
            span: name.span(),
        },
        target,
        span: node.span(),
    })))
}

/// A `Block` node's one expression.
fn block_expression(cst: &LosslessCst, block: &CstNode) -> Result<ExpressionForm, FormsRefusal> {
    let block_items = items(cst, block);
    let (expression, spans) = expression(cst, only(&block_items, Production::Expression, block)?)?;
    Ok(ExpressionForm { expression, spans })
}
