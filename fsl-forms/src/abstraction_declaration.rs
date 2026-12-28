// SPDX-License-Identifier: AGPL-3.0-or-later
//! The abstraction relation's S2 form (FSL FR-304, FSpec FR-450): an
//! `abstraction Name using p { binding+ }` declaration, with `type`,
//! `population`, `relationship` and `operation` bindings.
//!
//! This module reads the CST of one `AbstractionDeclaration` and builds its
//! [`AbstractionDeclarationForm`]. It selects no meaning, the same contract
//! `value`'s productions keep (FR-091): the model names stay spelled and
//! spanned, and each Rust spelling is the source bytes between its quotes,
//! unchecked. FSpec FR-450 owns the Rust syntax and its refusals; S3 checks
//! them.

use fsl_cst::{CstNode, CstToken, LosslessCst, Production, TokenKind};
use fsl_foundation::{NonEmptyVec, Span};
use ix_trace_rs::implements;

use super::dispatch::{Construct, FormsRefusal};
use super::syntax::TypeForm;
use super::syntax::{DeclarationForm, DeclaredName, NameForm, UsingAlias};
use super::value::{
    items, name_form, nodes_of, only, production_node, text, tokens_of, type_form, unexpected, Item,
};

/// A quoted Rust spelling: the source bytes between the quotes, and the span
/// of the string token. FR-450 "Rust spellings": the content has no escape
/// sequence, so a backslash in it is a defect S3 reports, and it is kept as
/// written.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RustSpelling {
    /// The content between the quotes, as written.
    pub text: String,
    /// The span of the quoted string, quotes included.
    pub span: Span,
}

/// An `abstraction Name using p { ... }` declaration (FR-304).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AbstractionDeclarationForm {
    /// The declared name.
    pub name: DeclaredName,
    /// The `using` alias.
    pub profile: UsingAlias,
    /// The bindings in source order; never empty.
    pub bindings: NonEmptyVec<AbstractionBindingForm>,
    /// The span of the whole declaration, closing brace included.
    pub span: Span,
}

/// One binding of an abstraction declaration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum AbstractionBindingForm {
    /// `type M::T to "path" { f to "x"; } ;`.
    Object(ObjectBindingForm),
    /// `population M::P to "path";`.
    Population(PopulationBindingForm),
    /// `relationship M::R to "path" { source field "s"; target field "t"; ... }`.
    Relationship(RelationshipBindingForm),
    /// `operation M::T::o to "path" receiver "r" (a to "x") ;`.
    Frame(FrameBindingForm),
}

/// `type M::T to "path" [{ field-binding+ }] ;`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ObjectBindingForm {
    /// The object type's name as written, `M::T`.
    pub model_type: NameForm,
    /// The Rust type's path.
    pub rust_type: RustSpelling,
    /// The direct Rust field that carries stable object identity, when authored.
    pub identity: Option<RustSpelling>,
    /// The selected constructor, with arguments in source order.
    pub constructor: Option<ConstructorForm>,
    /// The field bindings in source order; empty when no braces are written.
    pub fields: Vec<FieldBindingForm>,
    /// The span of the whole binding, `;` included.
    pub span: Span,
}

/// An authored `construct` suffix.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ConstructorForm {
    /// The Rust constructor.
    pub path: RustSpelling,
    /// The model fields in the authored call order.
    pub arguments: Vec<DeclaredName>,
    /// The complete suffix span.
    pub span: Span,
}

/// `field to "x";` inside an object binding.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FieldBindingForm {
    /// The field's name as written.
    pub field: DeclaredName,
    /// The Rust selector.
    pub selector: FieldSelectorForm,
    /// Forward and inverse conversion functions, when authored.
    pub conversion: Option<[RustSpelling; 2]>,
    /// The FSL meaning and member map, when required or explicitly stated.
    pub view: Option<ValueViewForm>,
    /// The span of the whole field binding, `;` included.
    pub span: Span,
}

/// The Rust observation selected for an object field.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FieldSelectorForm {
    /// Direct Rust field.
    Field(RustSpelling),
    /// Rust getter path.
    Getter(RustSpelling),
}

/// `population M::P to "path";`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PopulationBindingForm {
    /// The population's name as written, `M::P`.
    pub population: NameForm,
    /// The Rust path from the implementation state root to the collection.
    pub collection: RustSpelling,
    /// The span of the whole binding, `;` included.
    pub span: Span,
}

/// `relationship M::R to "path" { ... }`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RelationshipBindingForm {
    /// The relationship's name as written, `M::R`.
    pub relationship: NameForm,
    /// The Rust path from the implementation root to the extent collection.
    pub collection: RustSpelling,
    /// The field selectors in source order; checker validates required and duplicate selectors.
    pub selectors: Vec<RelationshipSelectorForm>,
    /// The complete binding span, including `;`.
    pub span: Span,
}

/// One direct Rust field selector for a relationship extent.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RelationshipSelectorForm {
    /// The selected endpoint or position field.
    pub kind: RelationshipSelectorKind,
    /// The Rust field spelling.
    pub field: RustSpelling,
    /// The selector span.
    pub span: Span,
}

/// The kind of relationship extent field selector.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum RelationshipSelectorKind {
    /// Source endpoint reference.
    Source,
    /// Target endpoint reference.
    Target,
    /// Source-end position for an ordered end.
    SourcePosition,
    /// Target-end position for an ordered end.
    TargetPosition,
}

/// `operation M::T::o to "path" receiver "r" (a to "x", ...);`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FrameBindingForm {
    /// The operation's name as written, `M::T::o`.
    pub operation: NameForm,
    /// The Rust function's path.
    pub function: RustSpelling,
    /// The function input that carries the operation's context object.
    pub receiver: RustSpelling,
    /// The parameter bindings in source order.
    pub parameters: Vec<ParameterBindingForm>,
    /// The implementation function's result meaning, when present.
    pub result_view: Option<ValueViewForm>,
    /// The authored union outcome list.
    pub outcomes: Option<OutcomeBindingsForm>,
    /// Rust type arguments in source order.
    pub type_arguments: Option<Vec<RustSpelling>>,
    /// Model writes, with their source locations.
    pub effects: Option<Vec<DeclaredName>>,
    /// The controlled executor, when authored.
    pub executor: Option<RustSpelling>,
    /// The span of the whole binding, `;` included.
    pub span: Span,
}

/// The cases in an operation's result adapter.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OutcomeBindingsForm {
    /// The authored outcomes in source order.
    pub arms: Vec<OutcomeForm>,
    /// The closing brace, where omitted arms are diagnosed.
    pub closing_brace: Span,
}

/// One case in an operation's result adapter.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OutcomeForm {
    /// The Rust constructor path.
    pub path: RustSpelling,
    /// The model result union tag.
    pub tag: DeclaredName,
}

/// `parameter to "x"` inside a frame binding.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ParameterBindingForm {
    /// The operation parameter's name as written.
    pub parameter: DeclaredName,
    /// The Rust parameter.
    pub rust_parameter: RustSpelling,
    /// The FSL meaning and member map, when required or explicitly stated.
    pub view: Option<ValueViewForm>,
    /// The span of the parameter binding.
    pub span: Span,
}

/// `means <type-reference> [{ member to "rustMember" [means ...]; ... }]`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ValueViewForm {
    /// The FSL value type as authored.
    pub value_type: TypeForm,
    /// Rust member mappings in source order.
    pub members: Vec<ValueViewMemberForm>,
    /// The span of the complete view.
    pub span: Span,
}

/// One member in a recursive value view.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ValueViewMemberForm {
    /// The FSL member name.
    pub member: DeclaredName,
    /// The corresponding Rust member name.
    pub rust_name: RustSpelling,
    /// The nested view, if the member is itself a composite value.
    pub view: Option<ValueViewForm>,
    /// The span of the complete member mapping.
    pub span: Span,
}

/// `abstraction Name using p { binding+ }` (FR-304 "Placement").
#[implements("FR-304-AC-8")]
pub(crate) fn declaration(construct: Construct<'_>) -> Result<DeclarationForm, FormsRefusal> {
    let cst = construct.cst;
    let node = production_node(construct)?;
    let declaration_items = items(cst, node);
    // `abstraction Name using p { ... }`: the declaration's own name and its
    // `using` alias are its only two direct identifier tokens.
    let [name, alias] = tokens_of(&declaration_items, TokenKind::Identifier)[..] else {
        return Err(unexpected(node));
    };
    let mut bindings = Vec::new();
    for item in declaration_items.iter().copied() {
        let Item::Node(child) = item else {
            continue;
        };
        bindings.push(match child.production() {
            Production::ObjectBinding => {
                AbstractionBindingForm::Object(object_binding(cst, child)?)
            }
            Production::PopulationBinding => {
                AbstractionBindingForm::Population(population_binding(cst, child)?)
            }
            Production::RelationshipBinding => {
                AbstractionBindingForm::Relationship(relationship_binding(cst, child)?)
            }
            Production::FrameBinding => AbstractionBindingForm::Frame(frame_binding(cst, child)?),
            _ => return Err(unexpected(child)),
        });
    }
    let bindings = NonEmptyVec::try_from_vec(bindings).map_err(|_| unexpected(node))?;
    Ok(DeclarationForm::Abstraction(Box::new(
        AbstractionDeclarationForm {
            name: named(name, node)?,
            profile: UsingAlias {
                alias: text(alias, node)?,
                span: alias.span(),
            },
            bindings,
            span: node.span(),
        },
    )))
}

/// `type M::T to "path" [{ f to "x"; ... }] ;`.
fn object_binding(cst: &LosslessCst, node: &CstNode) -> Result<ObjectBindingForm, FormsRefusal> {
    let binding_items = items(cst, node);
    let texts = tokens_of(&binding_items, TokenKind::Text);
    let Some(path) = texts.first().copied() else {
        return Err(unexpected(node));
    };
    let fields = nodes_of(&binding_items, Production::FieldBinding)
        .into_iter()
        .map(|field| field_binding(cst, field))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(ObjectBindingForm {
        model_type: name_form(cst, only(&binding_items, Production::TypeName, node)?)?,
        rust_type: rust_spelling(path, node)?,
        identity: texts
            .get(1)
            .map(|token| rust_spelling(token, node))
            .transpose()?,
        constructor: nodes_of(&binding_items, Production::BindingConstructor)
            .first()
            .map(|node| {
                let items = items(cst, node);
                Ok(ConstructorForm {
                    path: single_rust_spelling(&items, node)?,
                    arguments: binding_names(&items, node)?,
                    span: node.span(),
                })
            })
            .transpose()?,
        fields,
        span: node.span(),
    })
}

/// `relationship M::R to "path" { ... }`.
fn relationship_binding(
    cst: &LosslessCst,
    node: &CstNode,
) -> Result<RelationshipBindingForm, FormsRefusal> {
    let binding_items = items(cst, node);
    let [path] = tokens_of(&binding_items, TokenKind::Text)[..] else {
        return Err(unexpected(node));
    };
    let selectors = nodes_of(&binding_items, Production::RelationshipSelector)
        .into_iter()
        .map(|selector| relationship_selector(cst, selector))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(RelationshipBindingForm {
        relationship: name_form(cst, only(&binding_items, Production::ModelName, node)?)?,
        collection: rust_spelling(path, node)?,
        selectors,
        span: node.span(),
    })
}

fn relationship_selector(
    cst: &LosslessCst,
    node: &CstNode,
) -> Result<RelationshipSelectorForm, FormsRefusal> {
    let binding_items = items(cst, node);
    let [field] = tokens_of(&binding_items, TokenKind::Text)[..] else {
        return Err(unexpected(node));
    };
    let selector = binding_items
        .iter()
        .find_map(|item| match item {
            Item::Token(token)
                if matches!(
                    token.spelling(),
                    b"source" | b"target" | b"source_position" | b"target_position"
                ) =>
            {
                Some(*token)
            }
            Item::Token(_) | Item::Node(_) => None,
        })
        .ok_or_else(|| unexpected(node))?;
    let kind = match selector.spelling() {
        b"source" => RelationshipSelectorKind::Source,
        b"target" => RelationshipSelectorKind::Target,
        b"source_position" => RelationshipSelectorKind::SourcePosition,
        b"target_position" => RelationshipSelectorKind::TargetPosition,
        _ => return Err(unexpected(node)),
    };
    Ok(RelationshipSelectorForm {
        kind,
        field: rust_spelling(field, node)?,
        span: node.span(),
    })
}

/// `f to "x";`.
fn field_binding(cst: &LosslessCst, node: &CstNode) -> Result<FieldBindingForm, FormsRefusal> {
    let binding_items = items(cst, node);
    let selector = if let Some(getter) = nodes_of(&binding_items, Production::BindingGetter).first()
    {
        FieldSelectorForm::Getter(single_rust_spelling(&items(cst, getter), getter)?)
    } else {
        FieldSelectorForm::Field(single_rust_spelling(&binding_items, node)?)
    };
    Ok(FieldBindingForm {
        field: named(leading_token(&binding_items, node)?, node)?,
        selector,
        conversion: nodes_of(&binding_items, Production::BindingConversion)
            .first()
            .map(|conversion| {
                let conversion_items = items(cst, conversion);
                let [forward, inverse] = tokens_of(&conversion_items, TokenKind::Text)[..] else {
                    return Err(unexpected(conversion));
                };
                Ok([
                    rust_spelling(forward, conversion)?,
                    rust_spelling(inverse, conversion)?,
                ])
            })
            .transpose()?,
        view: value_view(cst, &binding_items)?,
        span: node.span(),
    })
}

/// `population M::P to "path";`.
fn population_binding(
    cst: &LosslessCst,
    node: &CstNode,
) -> Result<PopulationBindingForm, FormsRefusal> {
    let binding_items = items(cst, node);
    let [path] = tokens_of(&binding_items, TokenKind::Text)[..] else {
        return Err(unexpected(node));
    };
    Ok(PopulationBindingForm {
        population: name_form(cst, only(&binding_items, Production::ModelName, node)?)?,
        collection: rust_spelling(path, node)?,
        span: node.span(),
    })
}

/// `operation M::T::o to "path" receiver "r" (a to "x", ...);`.
fn frame_binding(cst: &LosslessCst, node: &CstNode) -> Result<FrameBindingForm, FormsRefusal> {
    let binding_items = items(cst, node);
    // The function path, then the receiver: the binding's only two direct
    // string tokens, in that order.
    let [function, receiver] = tokens_of(&binding_items, TokenKind::Text)[..] else {
        return Err(unexpected(node));
    };
    let parameters = nodes_of(&binding_items, Production::ParameterBinding)
        .into_iter()
        .map(|parameter| parameter_binding(cst, parameter))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(FrameBindingForm {
        operation: name_form(cst, only(&binding_items, Production::OperationName, node)?)?,
        function: rust_spelling(function, node)?,
        receiver: rust_spelling(receiver, node)?,
        parameters,
        result_view: nodes_of(&binding_items, Production::ResultView)
            .first()
            .map(|result| {
                let result_items = items(cst, result);
                let view = nodes_of(&result_items, Production::ValueView);
                let [view] = view[..] else {
                    return Err(unexpected(result));
                };
                value_view_node(cst, view)
            })
            .transpose()?,
        outcomes: nodes_of(&binding_items, Production::BindingOutcomes)
            .first()
            .map(|outcomes| {
                let outcome_items = items(cst, outcomes);
                let Some(Item::Token(closing_brace)) = outcome_items.last() else {
                    return Err(unexpected(outcomes));
                };
                let arms = nodes_of(&outcome_items, Production::BindingOutcome)
                    .into_iter()
                    .map(|outcome| {
                        let items = items(cst, outcome);
                        let [Item::Token(path), _, Item::Token(tag), _] = items.as_slice() else {
                            return Err(unexpected(outcome));
                        };
                        Ok(OutcomeForm {
                            path: rust_spelling(path, outcome)?,
                            tag: named(tag, outcome)?,
                        })
                    })
                    .collect::<Result<_, _>>()?;
                Ok(OutcomeBindingsForm {
                    arms,
                    closing_brace: closing_brace.span(),
                })
            })
            .transpose()?,
        type_arguments: nodes_of(&binding_items, Production::BindingTypeArguments)
            .first()
            .map(|node| {
                tokens_of(&items(cst, node), TokenKind::Text)
                    .into_iter()
                    .map(|token| rust_spelling(token, node))
                    .collect::<Result<_, _>>()
            })
            .transpose()?,
        effects: nodes_of(&binding_items, Production::BindingEffects)
            .first()
            .map(|node| binding_names(&items(cst, node), node))
            .transpose()?,
        executor: nodes_of(&binding_items, Production::BindingExecutor)
            .first()
            .map(|node| single_rust_spelling(&items(cst, node), node))
            .transpose()?,
        span: node.span(),
    })
}

fn single_rust_spelling(
    binding_items: &[Item<'_>],
    node: &CstNode,
) -> Result<RustSpelling, FormsRefusal> {
    let [token] = tokens_of(binding_items, TokenKind::Text)[..] else {
        return Err(unexpected(node));
    };
    rust_spelling(token, node)
}

fn binding_names(
    binding_items: &[Item<'_>],
    node: &CstNode,
) -> Result<Vec<DeclaredName>, FormsRefusal> {
    binding_items
        .iter()
        .filter_map(|item| match item {
            Item::Token(token) => Some(*token),
            Item::Node(_) => None,
        })
        .skip_while(|token| token.spelling() != b"(")
        .skip(1)
        .take_while(|token| token.spelling() != b")")
        .filter(|token| token.spelling() != b",")
        .map(|token| named(token, node))
        .collect()
}

/// `a to "x"`.
fn parameter_binding(
    cst: &LosslessCst,
    node: &CstNode,
) -> Result<ParameterBindingForm, FormsRefusal> {
    let binding_items = items(cst, node);
    let [rust] = tokens_of(&binding_items, TokenKind::Text)[..] else {
        return Err(unexpected(node));
    };
    Ok(ParameterBindingForm {
        parameter: named(leading_token(&binding_items, node)?, node)?,
        rust_parameter: rust_spelling(rust, node)?,
        view: value_view(cst, &binding_items)?,
        span: node.span(),
    })
}

/// Read the one optional value view directly nested under a binding.
fn value_view(
    cst: &LosslessCst,
    binding_items: &[Item<'_>],
) -> Result<Option<ValueViewForm>, FormsRefusal> {
    let views = nodes_of(binding_items, Production::ValueView);
    match views.as_slice() {
        [] => Ok(None),
        [view] => value_view_node(cst, view).map(Some),
        _ => Err(unexpected(views[1])),
    }
}

/// Read one recursive value view.
fn value_view_node(cst: &LosslessCst, node: &CstNode) -> Result<ValueViewForm, FormsRefusal> {
    let view_items = items(cst, node);
    let value_type = type_form(cst, only(&view_items, Production::TypeReference, node)?)?;
    let members = nodes_of(&view_items, Production::ValueViewMember)
        .into_iter()
        .map(|member| value_view_member(cst, member))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(ValueViewForm {
        value_type,
        members,
        span: node.span(),
    })
}

/// Read one member-to-Rust-name view entry.
fn value_view_member(
    cst: &LosslessCst,
    node: &CstNode,
) -> Result<ValueViewMemberForm, FormsRefusal> {
    let member_items = items(cst, node);
    let [rust_name] = tokens_of(&member_items, TokenKind::Text)[..] else {
        return Err(unexpected(node));
    };
    Ok(ValueViewMemberForm {
        member: named(leading_token(&member_items, node)?, node)?,
        rust_name: rust_spelling(rust_name, node)?,
        view: value_view(cst, &member_items)?,
        span: node.span(),
    })
}

/// The binding's leading token: its member name, an identifier or a word the
/// grammar reserves.
fn leading_token<'c>(items: &[Item<'c>], node: &CstNode) -> Result<&'c CstToken, FormsRefusal> {
    match items.first() {
        Some(Item::Token(token)) => Ok(*token),
        Some(Item::Node(_)) | None => Err(unexpected(node)),
    }
}

/// `token` as a declared name.
fn named(token: &CstToken, node: &CstNode) -> Result<DeclaredName, FormsRefusal> {
    Ok(DeclaredName {
        name: text(token, node)?,
        span: token.span(),
    })
}

/// A quoted string token as a Rust spelling: the bytes between its quotes.
fn rust_spelling(token: &CstToken, node: &CstNode) -> Result<RustSpelling, FormsRefusal> {
    let spelled = text(token, node)?;
    let content = spelled
        .strip_prefix('"')
        .and_then(|rest| rest.strip_suffix('"'))
        .ok_or_else(|| unexpected(node))?;
    Ok(RustSpelling {
        text: content.to_owned(),
        span: token.span(),
    })
}
