// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-103: the expression of a domain-package operation's `requires` or
//! `ensures` clause text, built by the production a unit `pre`/`post`
//! clause uses (FR-102, FR-146).
//!
//! The text is not a declaration, so this wraps it in the one clause
//! declaration the grammar has for a Boolean expression and reads the body
//! back out. S1 and S2 each run exactly as they do over a unit; nothing here
//! reads an expression a second way.

use filament_exact::Cancel;
use fsl_cst::{CompleteDiagnostic, ParserContext, SyntaxLimits};
use fsl_foundation::SourceIdentity;
use ix_trace_rs::implements;

use crate::dispatch::{build_unit, FormsRefusal};
use crate::syntax::{DeclarationForm, Expression, StateClauseForm, TypeForm};

const CLAUSE_PREFIX: &str = "language \"ix:native\" edition \"1-draft\";\nprofile p = \"filament.value.complete/v1\";\npre Clause using p on M::T::op { ";

/// Offset of the first authored byte in the parser's clause wrapper.
pub const CLAUSE_TEXT_OFFSET: usize = CLAUSE_PREFIX.len();

/// Why a clause text did not become an [`Expression`].
#[derive(Clone, Debug)]
pub enum ClauseTextRefusal {
    /// S1 refused the text, or read it with a diagnostic.
    Source(Box<CompleteDiagnostic>),
    /// S2 refused the parsed text.
    Forms(Box<FormsRefusal>),
    /// The text closed the wrapping clause early and declared more, or
    /// declared nothing: it is not one expression.
    NotOneExpression,
}

/// The expression `text` spells, parsed by the unit clause production. The
/// text is the body of a one-clause wrapper, so a text that is not exactly
/// one expression refuses [`ClauseTextRefusal::NotOneExpression`] or the
/// S1/S2 cause that read it.
#[implements("NFR-141-AC-10")]
pub fn parse_clause_text(
    context: &ParserContext,
    text: &str,
    limits: SyntaxLimits,
) -> Result<Expression, ClauseTextRefusal> {
    parse_clause_form(context, text, limits, &Cancel::new()).map(|clause| clause.body)
}

/// Parse the same expression as [`parse_clause_text`], retaining its S2 spans
/// in the clause wrapper so a caller can map them back to the authored source.
#[implements("FR-355-AC-4")]
pub fn parse_clause_form(
    context: &ParserContext,
    text: &str,
    limits: SyntaxLimits,
    cancel: &Cancel,
) -> Result<StateClauseForm, ClauseTextRefusal> {
    let unit = format!("{CLAUSE_PREFIX}{text} }}\n");
    let parsed = fsl_cst::parse_with_cancel(
        context,
        SourceIdentity::new("clause-text", "operation-clause"),
        "clause.native",
        unit.as_bytes(),
        limits,
        cancel,
    )
    .map_err(ClauseTextRefusal::Source)?;
    if let Some(diagnostic) = parsed.diagnostics().first() {
        return Err(ClauseTextRefusal::Source(Box::new(diagnostic.clone())));
    }
    let built =
        build_unit(&parsed).map_err(|refusal| ClauseTextRefusal::Forms(Box::new(refusal)))?;
    let (_, forms) = built.into_parts();
    let mut forms = forms.into_iter();
    match (forms.next(), forms.next()) {
        (Some(parsed), None) => match parsed.into_form() {
            DeclarationForm::StateClause(clause) => Ok(*clause),
            _ => Err(ClauseTextRefusal::NotOneExpression),
        },
        _ => Err(ClauseTextRefusal::NotOneExpression),
    }
}

/// The type `text` spells, read by the production a function parameter's
/// type uses. An extension's typed-node schema spells each clause's core
/// `type-ref` this way (FSpec FR-467 "Members"); the text is wrapped in the
/// one declaration the grammar has that carries a type, and the parameter's
/// type is read back out, so S1 and S2 read a type exactly as they do in a
/// unit.
#[implements("NFR-141-AC-10")]
pub fn parse_type_text(context: &ParserContext, text: &str) -> Result<TypeForm, ClauseTextRefusal> {
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\nprofile p = \"filament.value.complete/v1\";\nfunction t using p(x: {text}): Boolean pure {{ true }}\n"
    );
    let parsed = fsl_cst::parse(
        context,
        SourceIdentity::new("type-text", "type-ref"),
        "type.native",
        unit.as_bytes(),
        SyntaxLimits::default(),
    )
    .map_err(ClauseTextRefusal::Source)?;
    let built =
        build_unit(&parsed).map_err(|refusal| ClauseTextRefusal::Forms(Box::new(refusal)))?;
    let (_, forms) = built.into_parts();
    let mut forms = forms.into_iter();
    match (forms.next(), forms.next()) {
        (Some(parsed), None) => match parsed.into_form() {
            DeclarationForm::Function(function) => {
                let mut parameters = function.parameters.into_iter();
                match (parameters.next(), parameters.next()) {
                    (Some((_, value_type)), None) => Ok(value_type),
                    _ => Err(ClauseTextRefusal::NotOneExpression),
                }
            }
            _ => Err(ClauseTextRefusal::NotOneExpression),
        },
        _ => Err(ClauseTextRefusal::NotOneExpression),
    }
}
