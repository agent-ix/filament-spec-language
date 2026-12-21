// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-110 "Layer selection": S3 admits a declaration whose `using` alias
//! names a header profile resolved to a layer under exactly the
//! admitted-form set of that layer's `requires` closure
//! ([`HeaderLayer::admitted_forms`]), and refuses a form outside it with
//! `unsupported_construct` at the form's span, naming the layer.
//!
//! A model construct (FR-361 item 5) is admitted by the model layer and its
//! temporal successor. In
//! a unit that does not select the model profile the unit-level gate
//! ([`super::model_gate`]) is its only refusal, so this rule skips it there
//! (FR-361 item 12).
//!
//! The classification of the unit language's forms is [`expression_form`]:
//! one exhaustive `match` over [`ExprNode`] with no wildcard arm, so a new
//! expression form does not compile until it is classified. The reads and
//! labels of a `hyper` clause belong to the temporal family, which no layer
//! gates.

use crate::check::node_walk::NodeWalk;
use filament_checked::node::NodeKind;
use std::collections::BTreeSet;

use fsl_forms::{
    BinaryOperator, BinderQuery, DeclarationKind, ExprNode, Expression, ExpressionSpans,
    FunctionDeclaration, OperationBodyForm, StateClauseForm, StateGraphClaimForm,
};
use fsl_foundation::Span;

use super::assemble::{AssemblyCause, AssemblyError};
use crate::value::layer::{HeaderLayer, LayerForm};
use filament_exact::ValueType;
use filament_semantic_value::declaration::{CompositeShape, FieldDeclaration, TypeEnvironment};

/// Check each equality's typed operands against the declaration's selected
/// layer. References are leaves: their target's fields are not contained values.
/// Composites are looked up under `exact`; a stop is refused at its equality.
pub(super) fn typed_equalities(
    body: &filament_checked::CheckedBody,
    selection: Option<&fsl_foundation::selection::AuthoredProfileSelection>,
    types: &TypeEnvironment,
    spans: Option<&ExpressionSpans>,
    exact: super::exact_ops::Exact<'_>,
) -> Option<super::SemanticCheckRefusal> {
    let selected = HeaderLayer::from_identity(&selection?.selection.identity)?;
    let admitted = HeaderLayer::closure(&[selected]);
    for node in body.root().descendants() {
        let NodeKind::Equality(_, _, left, right) = node.kind() else {
            continue;
        };
        let mut reference = false;
        let mut whole_value = false;
        let mut seen = BTreeSet::new();
        let mut pending = vec![node.at(*left).value_type(), node.at(*right).value_type()];
        while let Some(value_type) = pending.pop() {
            match value_type {
                // A clock-place reference is read through the state graph as
                // an object reference was before it became its own value.
                ValueType::Reference(_) | ValueType::ClockReference => reference = true,
                ValueType::Option(payload) => {
                    whole_value = true;
                    pending.push(payload);
                }
                ValueType::Collection(collection) => {
                    whole_value = true;
                    pending.push(collection.element());
                }
                ValueType::Composite(key) => {
                    whole_value = true;
                    if !seen.insert(key) {
                        continue;
                    }
                    let declaration = match types.composite(key, exact.bounds(), exact.storage()) {
                        Ok(declaration) => declaration,
                        Err(stop) => {
                            return Some(super::stage_exec::stop_refusal(node.location(), &stop));
                        }
                    };
                    match declaration.map(|declaration| declaration.shape()) {
                        Some(CompositeShape::Record(fields)) => {
                            pending.extend(fields.iter().map(FieldDeclaration::value_type));
                        }
                        Some(CompositeShape::Tuple(positions)) => pending.extend(positions),
                        Some(CompositeShape::Union(members)) => {
                            pending.extend(members.iter().flat_map(|member| member.positions()));
                        }
                        None => {}
                    }
                }
                ValueType::Boolean
                | ValueType::Integer
                | ValueType::Int(_)
                | ValueType::Rational(_)
                | ValueType::Decimal(_)
                | ValueType::Float(_)
                | ValueType::Quantity(_)
                | ValueType::BoundedQuantity(_)
                | ValueType::CarriedQuantity(_)
                | ValueType::Text(_)
                | ValueType::String
                | ValueType::Uuid
                | ValueType::Timestamp
                | ValueType::Bytes
                | ValueType::JsonObject
                | ValueType::Enum(_)
                | ValueType::Map(_)
                | ValueType::Population(_) => {}
            }
        }
        let required = [
            (reference, HeaderLayer::StateGraph),
            (whole_value, HeaderLayer::ValueComplete),
        ]
        .into_iter()
        .find_map(|(present, required)| {
            (present && !admitted.contains(&required)).then_some(required)
        });
        if let Some(required) = required {
            return Some(super::SemanticCheckRefusal {
                location: node.location().clone(),
                cause: Box::new(super::CheckCause::LayerEquality {
                    selected,
                    required,
                    span: spans.and_then(|spans| spans.operator_span_at(node.location())),
                }),
            });
        }
    }
    None
}

/// The admitted-form set one `using` alias selects, with the names of the
/// unit's own predicates, which tell a named predicate call from any other
/// call.
pub(crate) struct LayerAdmission<'a> {
    layer: HeaderLayer,
    admitted: BTreeSet<LayerForm>,
    predicates: &'a BTreeSet<&'a str>,
    /// Whether the unit selects the model profile (FR-361 item 1).
    unit_selects_model: bool,
}

impl<'a> LayerAdmission<'a> {
    /// The admission under `layer`'s `requires` closure, in a unit that
    /// selects the model profile when `unit_selects_model`.
    pub(crate) fn new(
        layer: HeaderLayer,
        predicates: &'a BTreeSet<&'a str>,
        unit_selects_model: bool,
    ) -> Self {
        Self {
            layer,
            admitted: layer.admitted_forms(),
            predicates,
            unit_selects_model,
        }
    }

    /// Whether `form` is outside the admitted set and this rule, not the
    /// unit-level model gate, refuses it.
    fn refuses(&self, form: LayerForm) -> bool {
        !self.admitted.contains(&form) && (self.unit_selects_model || !form.is_model_construct())
    }

    /// The refusal of an `operation-body` declaration whose `using` alias
    /// resolved to this layer, at the declaration's span, else the first
    /// expression form of its body, in source order, at its span.
    pub(crate) fn operation_body(&self, body: &OperationBodyForm) -> Option<AssemblyError> {
        let whole = body.spans.declaration;
        self.declaration(LayerForm::OperationBody, whole)
            .or_else(|| self.expression(&body.body, &body.spans.body, whole))
    }

    /// The refusal of the first form of `function` outside the set, if any:
    /// the declaration form at the declaration's span, else the first
    /// expression form of the body or `decreases` measure, in source order,
    /// at its span.
    pub(crate) fn function(&self, function: &FunctionDeclaration) -> Option<AssemblyError> {
        self.function_with_body_admission(function, self)
    }

    /// The function declaration and its measure use the function's selected
    /// layer, while its body may derive a wider family from constructs it
    /// writes (FR-361, FR-125).
    pub(crate) fn function_with_body_admission(
        &self,
        function: &FunctionDeclaration,
        body_admission: &Self,
    ) -> Option<AssemblyError> {
        let declaration = match function.kind() {
            DeclarationKind::Function => LayerForm::FunctionDeclaration,
            DeclarationKind::Predicate => LayerForm::PredicateDeclaration,
        };
        let spans = function.spans();
        let whole = spans.map(|spans| spans.declaration).or_else(|| {
            // A declaration read from source carries its spans; the alias
            // is the nearest located part of one built by hand.
            function.using().map(|using| using.span)
        })?;
        if let Some(refusal) = self.declaration(declaration, whole) {
            return Some(refusal);
        }
        let spans = spans?;
        body_admission
            .expression(&function.body, &spans.body, whole)
            .or_else(|| {
                let (measure, measure_spans) =
                    function.measure.as_ref().zip(spans.measure.as_ref())?;
                self.expression(measure, measure_spans, whole)
            })
    }

    /// Whether a source function body needs model-family typing. Its
    /// `decreases` measure remains in its declared family.
    pub(crate) fn body_needs_model_family(&self, function: &FunctionDeclaration) -> bool {
        body_needs_model_family(&function.body)
    }

    /// The refusal of the first form of a state clause outside the set, if
    /// any, as [`Self::function`] gives it.
    pub(crate) fn state_clause(&self, clause: &StateClauseForm) -> Option<AssemblyError> {
        let whole = clause.spans.declaration;
        self.declaration(LayerForm::StateClause, whole)
            .or_else(|| self.expression(&clause.body, &clause.spans.body, whole))
    }

    /// The refusal of the first form of a state-graph claim outside the set,
    /// if any: as a state clause is admitted, then each predicate's
    /// expression forms in source order.
    pub(crate) fn state_graph_claim(&self, claim: &StateGraphClaimForm) -> Option<AssemblyError> {
        self.declaration(LayerForm::StateClause, claim.span)
            .or_else(|| {
                super::state_graph_claim::predicates(&claim.kind)
                    .into_iter()
                    .flat_map(|(_, predicate)| &predicate.operands)
                    .find_map(|operand| {
                        self.expression(&operand.expression, &operand.spans, claim.span)
                    })
            })
    }

    fn declaration(&self, form: LayerForm, span: Span) -> Option<AssemblyError> {
        self.refuses(form).then(|| self.refusal(form, span))
    }

    fn expression(
        &self,
        body: &Expression,
        spans: &ExpressionSpans,
        whole: Span,
    ) -> Option<AssemblyError> {
        let mut found = None;
        visit_located_operators(body, spans, whole, |node, span, operator| {
            let form = expression_form(node, self.predicates).filter(|form| self.refuses(*form))?;
            // A binary operator is the construct refused: it is located at
            // its own token, not at the whole expression it forms.
            found = Some(self.refusal(form, operator.unwrap_or(span)));
            Some(())
        });
        found
    }

    fn refusal(&self, form: LayerForm, span: Span) -> AssemblyError {
        AssemblyError {
            cause: AssemblyCause::UnsupportedLayerForm {
                layer: self.layer,
                form,
            },
            span,
        }
    }
}

/// Whether an expression needs model-family typing. Kept independent of
/// source spans so the family derivation also applies to declarations built
/// directly for a checked package.
pub(crate) fn body_needs_model_family(body: &Expression) -> bool {
    let mut pending = vec![body.root()];
    while let Some(node) = pending.pop() {
        if matches!(
            node.node(),
            ExprNode::Field { .. }
                | ExprNode::Deref(_)
                | ExprNode::Reaches { .. }
                | ExprNode::AllInstances { .. }
                | ExprNode::Lookup { .. }
                | ExprNode::Dispatch { .. }
        ) {
            return true;
        }
        pending.extend(node.children());
    }
    false
}

/// The unqualified function names called by a value expression. Model-family
/// derivation uses these edges from model-context roots to distinguish their
/// helpers from unrelated top-level functions.
pub(crate) fn called_functions(body: &Expression) -> Vec<String> {
    let mut calls = Vec::new();
    let mut pending = vec![body.root()];
    while let Some(node) = pending.pop() {
        if let ExprNode::Call { name, .. } = node.node() {
            if name.segments.len() == 1 {
                calls.push(name.name.clone());
            }
        }
        pending.extend(node.children());
    }
    calls
}

/// Visit the nodes of `body` in source order with the span each is written
/// at, `whole` for a node with none, until `visit` returns `Some`.
pub(super) fn visit_located(
    body: &Expression,
    spans: &ExpressionSpans,
    whole: Span,
    mut visit: impl FnMut(&ExprNode, Span) -> Option<()>,
) {
    visit_located_operators(body, spans, whole, |node, span, _| visit(node, span));
}

/// [`visit_located`] that also passes the operator token of a binary
/// expression read from source.
pub(super) fn visit_located_operators(
    body: &Expression,
    spans: &ExpressionSpans,
    whole: Span,
    mut visit: impl FnMut(&ExprNode, Span, Option<Span>) -> Option<()>,
) {
    let mut pending = vec![(body.root(), Some(spans.root()))];
    while let Some((node, located)) = pending.pop() {
        let span = located.and_then(|id| spans.span(id)).unwrap_or(whole);
        let operator = located.and_then(|id| spans.operator_span(id));
        if visit(node.node(), span, operator).is_some() {
            return;
        }
        // Source order: the first child is popped first.
        for (index, child) in node.children().into_iter().enumerate().rev() {
            pending.push((child, located.and_then(|id| spans.child(id, index))));
        }
    }
}

/// The form an expression node is, where a layer's admitted-form set
/// decides it. `None` is a form every layer admits (a state-core scalar,
/// presence or control form) or one another requirement gates: FR-361 item 7
/// leaves `allInstances` ungated and the protocol clause family owns a
/// protocol reference.
#[ix_trace_rs::string_edge]
pub(super) fn expression_form(node: &ExprNode, predicates: &BTreeSet<&str>) -> Option<LayerForm> {
    match node {
        ExprNode::Call { name, .. } => Some(if predicates.contains(name.name.as_str()) {
            LayerForm::NamedPredicateCall
        } else {
            LayerForm::ValueConstruct
        }),
        ExprNode::Binary { operator, .. } => match operator {
            BinaryOperator::IntegerDiv
            | BinaryOperator::IntegerRem
            | BinaryOperator::IntegerMod => Some(LayerForm::ValueConstruct),
            BinaryOperator::Add
            | BinaryOperator::Subtract
            | BinaryOperator::Multiply
            | BinaryOperator::Divide
            | BinaryOperator::Equal
            | BinaryOperator::NotEqual
            | BinaryOperator::Less
            | BinaryOperator::LessOrEqual
            | BinaryOperator::Greater
            | BinaryOperator::GreaterOrEqual
            | BinaryOperator::And
            | BinaryOperator::Or
            | BinaryOperator::Implies => None,
        },
        ExprNode::Query { query, .. } => match query {
            BinderQuery::Map | BinderQuery::Filter => Some(LayerForm::SequenceQuery),
            BinderQuery::FlatMap => Some(LayerForm::ValueConstruct),
            BinderQuery::Forall | BinderQuery::Exists | BinderQuery::Only => None,
        },
        ExprNode::Count { .. } | ExprNode::Sum { .. } => Some(LayerForm::SequenceQuery),
        ExprNode::Deref(_) | ExprNode::Reaches { .. } => Some(LayerForm::ObjectNavigation),
        ExprNode::Case(_)
        | ExprNode::Record { .. }
        | ExprNode::Collection { .. }
        | ExprNode::Map { .. }
        | ExprNode::Float32(_)
        | ExprNode::Float64(_)
        | ExprNode::Convert { .. }
        | ExprNode::Flatten(_)
        | ExprNode::DropFirst(_)
        | ExprNode::RemoveOne { .. }
        | ExprNode::Accumulate { .. } => Some(LayerForm::ValueConstruct),
        ExprNode::Boolean(_)
        | ExprNode::Absent
        | ExprNode::Null
        | ExprNode::Integer(_)
        | ExprNode::Rational(..)
        | ExprNode::DecimalValue { .. }
        | ExprNode::Quantity(_)
        | ExprNode::String(_)
        | ExprNode::ReferenceLiteral { .. }
        | ExprNode::Name(_)
        | ExprNode::Let { .. }
        | ExprNode::If { .. }
        | ExprNode::Negate(_)
        | ExprNode::Power { .. }
        | ExprNode::Not(_)
        | ExprNode::Field { .. }
        | ExprNode::Ref(_)
        | ExprNode::Select { .. }
        | ExprNode::Index { .. }
        | ExprNode::Present(_)
        | ExprNode::Value(_)
        | ExprNode::Size { .. }
        | ExprNode::Contains { .. }
        | ExprNode::Pre(_)
        | ExprNode::SelfRef
        | ExprNode::Result
        | ExprNode::AllInstances { .. }
        | ExprNode::Population { .. }
        | ExprNode::Seq { .. }
        | ExprNode::Indexed { .. }
        | ExprNode::StepLabel { .. }
        | ExprNode::Stutter
        | ExprNode::ProtocolReference { .. } => None,
        ExprNode::Lookup { .. } => Some(LayerForm::Lookup),
        ExprNode::Dispatch { .. } => Some(LayerForm::DispatchCall),
        #[cfg(seam_probe)]
        ExprNode::__SeamProbe => None,
    }
}
