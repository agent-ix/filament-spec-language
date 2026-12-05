// SPDX-License-Identifier: AGPL-3.0-or-later
//! The induction declaration's S2 form (FR-1064): an `induction I of P {
//! members }` declaration carrying FSpec FR-347's base case, inductive step
//! and well-founded order.
//!
//! This module reads the CST of one `InductionDeclaration` and builds its
//! [`InductionDeclarationForm`]. It selects no meaning: every name stays
//! spelled and spanned, a member the source omits is absent, and a member
//! written twice is kept twice. S3 owns the checks.

use fsl_cst::{CstNode, LosslessCst, Production, TokenKind};
use fsl_foundation::Span;
use ix_trace_rs::implements;

use super::dispatch::{Construct, FormsRefusal};
use super::syntax::{DeclarationForm, DeclaredName};
use super::value::{items, nodes_of, production_node, text, tokens_of, unexpected, Item};

/// An `induction I of P { ... }` declaration (FR-1064).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InductionDeclarationForm {
    /// The declared induction name `I`.
    pub name: DeclaredName,
    /// The property predicate `P`, as written.
    pub property: DeclaredName,
    /// The members in source order.
    pub members: Vec<InductionMemberForm>,
    /// The span of the whole declaration, closing brace included.
    pub span: Span,
}

/// Which part of the inductive proof a member supplies.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum InductionMemberKind {
    /// `base B;`: the predicate that selects the minimal elements.
    Base,
    /// `step S;`: the predicate relating an element to one built from it.
    Step,
    /// `order O;`: the function giving the well-founded order.
    Order,
}

impl InductionMemberKind {
    /// The word that introduces the member.
    pub const fn word(self) -> &'static str {
        match self {
            Self::Base => "base",
            Self::Step => "step",
            Self::Order => "order",
        }
    }
}

/// One `base`, `step` or `order` member.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InductionMemberForm {
    /// Which part the member supplies.
    pub kind: InductionMemberKind,
    /// The declaration the member names, as written.
    pub target: DeclaredName,
    /// The span of the whole member, `;` included.
    pub span: Span,
}

/// `induction I of P { members }` (FR-1064).
#[implements("FR-1064-AC-2")]
pub(crate) fn declaration(construct: Construct<'_>) -> Result<DeclarationForm, FormsRefusal> {
    let cst = construct.cst;
    let node = production_node(construct)?;
    let declaration_items = items(cst, node);
    // `induction I of P`: the contextual leading word, then the declaration's
    // two direct identifier tokens, in that order.
    let [_, name, property] = tokens_of(&declaration_items, TokenKind::Identifier)[..] else {
        return Err(unexpected(node));
    };
    let members = nodes_of(&declaration_items, Production::InductionMember)
        .into_iter()
        .map(|member| member_form(cst, member))
        .collect::<Result<Vec<_>, _>>()?;
    for item in declaration_items.iter().copied() {
        if let Item::Node(child) = item {
            if child.production() != Production::InductionMember {
                return Err(unexpected(child));
            }
        }
    }
    let named = |token: &fsl_cst::CstToken| -> Result<DeclaredName, FormsRefusal> {
        Ok(DeclaredName {
            name: text(token, node)?,
            span: token.span(),
        })
    };
    Ok(DeclarationForm::Induction(Box::new(
        InductionDeclarationForm {
            name: named(name)?,
            property: named(property)?,
            members,
            span: node.span(),
        },
    )))
}

fn member_form(cst: &LosslessCst, node: &CstNode) -> Result<InductionMemberForm, FormsRefusal> {
    let member_items = items(cst, node);
    let [word, target] = tokens_of(&member_items, TokenKind::Identifier)[..] else {
        return Err(unexpected(node));
    };
    let kind = match text(word, node)?.as_str() {
        "base" => InductionMemberKind::Base,
        "step" => InductionMemberKind::Step,
        "order" => InductionMemberKind::Order,
        _ => return Err(unexpected(node)),
    };
    Ok(InductionMemberForm {
        kind,
        target: DeclaredName {
            name: text(target, node)?,
            span: target.span(),
        },
        span: node.span(),
    })
}
