// SPDX-License-Identifier: AGPL-3.0-or-later
//! Authoring observes the same active rows that the typer resolves against.

use std::collections::{BTreeMap, BTreeSet};
use std::mem::size_of;

use filament_checked::node::NodeId;
use filament_exact::{EffectiveId, NodeKey, Presence, ValueType};
use filament_semantic_value::{
    declaration::{CompositeShape, FieldDeclaration},
    location::ExpressionOwner,
};
use fsl_forms::{ExprNode, ExpressionSpans, FieldInitializer, NameForm};
use fsl_foundation::source::provenance::RawSourceRef;
use fsl_foundation::Span;
use ix_trace_rs::implements;

use super::super::authoring::{
    binding_site, CandidateObservation, HyperNamespace, ResolvedDeclarationType, ScopeObservation,
    State, Target,
};
use super::super::call_target::{resolve_with_import, ResolvedTarget};
use super::super::family::Application;
use super::super::{AuthoringObservation, AuthoringQueryKind};
use super::{
    CheckCause, Local, LocalKind, Location, NodeDraft, NodeKind, SemanticCheckRefusal, Typer,
};
use crate::value::layer::LayerForm;

impl<'a> Typer<'a> {
    pub(crate) fn with_authoring_spans(mut self, spans: Option<&'a ExpressionSpans>) -> Self {
        self.authoring_spans = spans.filter(|_| self.scope.authoring.is_some());
        self
    }

    /// Identify the authored spans of a body whose semantic lookup is ownerless.
    pub(crate) fn with_authoring_source(mut self, source: Option<&'a RawSourceRef>) -> Self {
        self.authoring_source = source.filter(|_| self.scope.authoring.is_some());
        self
    }

    #[implements("FSpec-FR-303-AC-4", "FSpec-FR-303-AC-5")]
    fn authoring(&self) -> Option<&AuthoringObservation> {
        self.scope.authoring.as_ref().filter(|query| {
            self.authoring_source
                .or(self.source_owner.as_ref())
                .or(self.scope.primary_source.as_ref())
                == Some(query.source().reference())
        })
    }

    pub(super) fn observe_binder(
        &self,
        location: &Location,
        slot: usize,
        site: Option<(&Location, usize)>,
    ) {
        let Some(query) = self
            .authoring()
            .filter(|query| query.kind() == AuthoringQueryKind::Navigation)
        else {
            return;
        };
        if let Some((node, ordinal)) = site {
            if query.admit_source_work() {
                if let Some(span) = self
                    .authoring_spans
                    .and_then(|spans| spans.binder_span_at(node, ordinal))
                {
                    query.definition(Target::Binder(binding_site(location, slot)), span);
                }
            }
        }
    }

    pub(super) fn observe_record_field(
        &self,
        span: Option<Span>,
        field: &filament_checked::node::RecordField,
        fields: &[filament_semantic_value::declaration::FieldDeclaration],
    ) {
        let (Some(query), Some(span)) = (self.authoring(), span) else {
            return;
        };
        if query.kind() == AuthoringQueryKind::Navigation {
            query.with_state(|state| {
                if state.charge(
                    1,
                    size_of::<(Span, Target)>().saturating_add(field.name().len()),
                ) {
                    state.uses.push((span, Target::RecordField(field.clone())));
                }
            });
            return;
        }
        if !query.contains(span) {
            return;
        }
        query.with_state(|state| {
            if !state.ambiguous.is_empty() || state.profile.is_none() {
                return;
            }
            if !state.charge(1, size_of::<ScopeObservation>()) {
                return;
            }
            let mut scope = ScopeObservation {
                region: span,
                replacement: span,
                candidates: Vec::new(),
            };
            for declared in fields {
                if !state.charge(0, declared.name().len()) {
                    return;
                }
                if !add_candidate(state, &mut scope, declared.name(), || {
                    Target::RecordField(filament_checked::node::RecordField::new(
                        field.declaration(),
                        declared.name(),
                    ))
                }) {
                    return;
                }
            }
            state.scope = Some(scope);
        });
    }

    fn observe_hyper_root(&self, namespace: HyperNamespace, name: &NameForm, location: &Location) {
        let Some(query) = self.authoring() else {
            return;
        };
        if query.admit_source_work() {
            let body = Location::root(location.origin.clone());
            query.hyper_role_use(&body, namespace, &name.name, name.span, None);
        }
    }

    pub(super) fn observe_finite_field(
        &self,
        trace: &NameForm,
        field: &str,
        span: Option<Span>,
        location: &Location,
    ) {
        let Some(query) = self.authoring() else {
            return;
        };
        self.observe_hyper_root(HyperNamespace::Trace, trace, location);
        let record = query.hyper_record_type(&Location::root(location.origin.clone()), &trace.name);
        let Some(record) = record else {
            return;
        };
        if let Some(CompositeShape::Record(fields)) = self
            .scope
            .types()
            .composite(&record, self.bounds(), self.storage())
            .ok()
            .flatten()
            .map(|declaration| declaration.shape())
        {
            self.observe_record_field(
                span,
                &filament_checked::node::RecordField::new(record, field),
                &fields,
            );
        }
    }

    pub(super) fn observe_execution_field(
        &self,
        execution: &NameForm,
        slot: usize,
        span: Option<Span>,
        location: &Location,
    ) {
        let Some(query) = self.authoring() else {
            return;
        };
        self.observe_hyper_root(HyperNamespace::Execution, execution, location);
        let Some(span) = span else {
            return;
        };
        let body = Location::root(location.origin.clone());
        if query.kind() == AuthoringQueryKind::Navigation {
            query.record_use(span, || Target::Binder(binding_site(&body, slot)));
        } else if query.contains(span) {
            query.with_state(|state| {
                let Some(fields) = self
                    .hyper
                    .as_ref()
                    .and_then(|hyper| hyper.executions.get(&execution.name))
                else {
                    return;
                };
                if state.profile.is_none() || !state.charge(1, size_of::<ScopeObservation>()) {
                    return;
                }
                let mut scope = ScopeObservation {
                    region: span,
                    replacement: span,
                    candidates: Vec::new(),
                };
                for (name, (slot, _)) in fields {
                    if !add_candidate(state, &mut scope, name, || {
                        Target::Binder(binding_site(&body, *slot))
                    }) {
                        return;
                    }
                }
                state.scope = Some(scope);
            });
        }
    }

    pub(super) fn observe_missing_record_field(&self, span: Option<Span>) {
        if let (Some(query), Some(span)) = (self.authoring(), span) {
            query.unbound(span);
        }
    }

    pub(super) fn observe_record_constructor(
        &self,
        name: &NameForm,
        key: &filament_exact::NodeKey,
        location: &Location,
    ) {
        let Some(query) = self.authoring() else {
            return;
        };
        if query.kind() == AuthoringQueryKind::Navigation {
            query.record_use(name.span, || Target::Declaration(key.clone()));
            return;
        }
        if !query.contains(name.span) {
            return;
        }
        query.with_state(|state| {
            if !state.ambiguous.is_empty()
                || !state.admits(LayerForm::ValueConstruct)
                || !state.charge(1, size_of::<ScopeObservation>())
            {
                return;
            }
            let mut scope = ScopeObservation {
                region: name.span,
                replacement: name.span,
                candidates: Vec::new(),
            };
            for spelling in self.scope.index.types.keys() {
                if !state.charge(1, 0) {
                    return;
                }
                if let Ok((record, _)) = self.record_declaration(spelling, location) {
                    if !add_candidate(state, &mut scope, spelling, || Target::Declaration(record)) {
                        return;
                    }
                }
            }
            state.scope = Some(scope);
        });
    }

    pub(super) fn observe_dispatch(
        &self,
        receiver: &ValueType,
        selected: &filament_checked::model::dispatch::DispatchOperation,
        arity: usize,
        location: &Location,
    ) {
        use super::super::state_model::{dispatch_lookup_in, DispatchLookup};

        let Some(query) = self.authoring() else {
            return;
        };
        let Some(postfix) = self
            .authoring_spans
            .and_then(|spans| spans.span_at(location))
        else {
            return;
        };
        let ValueType::Reference(receiver) = receiver else {
            return;
        };
        query.with_state(|state| {
            if !state.charge(1, 0) {
                return;
            }
            let Some(span) = state
                .dispatch_tokens
                .get(&(postfix.start, postfix.end))
                .copied()
            else {
                return;
            };
            let target = |operation: &filament_checked::model::dispatch::DispatchOperation| {
                Target::ModelOperation(
                    operation.selected_operation_owner.clone(),
                    operation.selected_operation.clone(),
                )
            };
            if query.kind() == AuthoringQueryKind::Navigation {
                if state.charge(
                    1,
                    size_of::<(Span, Target)>().saturating_add(selected.selected_operation.len()),
                ) {
                    state.uses.push((span, target(selected)));
                }
                return;
            }
            if !query.contains(span)
                || !state.ambiguous.is_empty()
                || state.incomplete_dispatch
                || !state.charge(1, size_of::<ScopeObservation>())
            {
                return;
            }
            let mut scope = ScopeObservation {
                region: span,
                replacement: span,
                candidates: Vec::new(),
            };
            let mut seen = BTreeSet::new();
            let supplemental = std::mem::take(&mut state.supplemental_dispatch);
            let operations = || self.scope.dispatch_operations().iter().chain(&supplemental);
            for operation in operations() {
                if !state.charge(1, size_of::<&str>()) {
                    return;
                }
                let name = operation.member.as_str();
                if &operation.receiver_type != receiver || !seen.insert(name) {
                    continue;
                }
                let DispatchLookup::Selected(_, operation) =
                    dispatch_lookup_in(self.scope, operations(), receiver, name, arity, || {
                        state.charge(1, 0)
                    })
                else {
                    continue;
                };
                if !state.charge(
                    1,
                    size_of::<Target>()
                        .saturating_add(operation.selected_operation.len())
                        .saturating_add(
                            size_of::<ValueType>().saturating_mul(operation.parameters.len()),
                        ),
                ) {
                    return;
                }
                let mut parameters = Vec::with_capacity(operation.parameters.len());
                for parameter in &operation.parameters {
                    let Some(parameter) = state.retained_copy(parameter) else {
                        return;
                    };
                    parameters.push(parameter);
                }
                let Some(result) = state.retained_copy(&operation.result) else {
                    return;
                };
                if !add_projected_candidate(
                    state,
                    &mut scope,
                    name,
                    target(operation),
                    ResolvedDeclarationType::AdmittedCallable { parameters, result },
                ) {
                    return;
                }
            }
            state.scope = Some(scope);
        });
    }

    pub(super) fn capture_model_receiver(&self, value_type: &ValueType) -> Option<EffectiveId> {
        let ValueType::Reference(object) = value_type else {
            return None;
        };
        self.authoring()?
            .with_state(|state| state.copy_object(object))
            .flatten()
    }

    pub(super) fn observe_model_member(
        &self,
        span: Span,
        receiver: &EffectiveId,
        reference: NodeId,
        selected: &NodeDraft,
        derefed: bool,
        field_reads: bool,
    ) {
        let Some(query) = self.authoring() else {
            return;
        };
        if query.kind() == AuthoringQueryKind::Navigation {
            match &selected.kind {
                NodeKind::Attribute { field, .. } => {
                    query.record_use(span, || Target::ModelField(field.clone()))
                }
                NodeKind::Navigate {
                    relationship, near, ..
                } => query.record_use(span, || {
                    Target::RelationshipEnd(relationship.clone(), *near)
                }),
                _ => {}
            }
            return;
        }
        if !query.contains(span) {
            return;
        }
        let exact = super::super::exact_ops::Exact::new(self.bounds(), self.storage());
        query.with_state(|state| {
            if !state.ambiguous.is_empty() || !state.charge(1, size_of::<ScopeObservation>()) {
                return;
            }
            let Some(attributes) = self.scope.types().attributes(receiver.clone()) else {
                return;
            };
            let field_names = attributes.iter().map(|attribute| attribute.field().name());
            let roles = self.scope.relationships().roles().filter(|_| !derefed);
            let mut seen = BTreeSet::new();
            let mut scope = ScopeObservation {
                region: span,
                replacement: span,
                candidates: Vec::new(),
            };
            for name in field_names.chain(roles) {
                if !state.charge(1, size_of::<&str>()) {
                    return;
                }
                if !seen.insert(name) {
                    continue;
                }
                let Ok(Some((declared, ends))) = super::super::state_model::attribute_candidates(
                    self.scope,
                    receiver,
                    name,
                    derefed,
                    exact,
                    |bytes| state.charge(1, bytes),
                ) else {
                    return;
                };
                let (target, value_type) = match (declared, ends.as_slice()) {
                    (Some(attribute), []) if field_reads => {
                        if !state.charge(1, name.len().saturating_add(size_of::<Target>())) {
                            return;
                        }
                        let field = attribute.identity();
                        let declared = attribute.field();
                        let value_type = match &selected.kind {
                            NodeKind::Attribute {
                                field: selected_field,
                                ..
                            } if selected_field == &field => state.copy_type(&selected.value_type),
                            _ if declared.presence() == Presence::Optional => {
                                if !state.charge(0, size_of::<ValueType>()) {
                                    return;
                                }
                                state
                                    .copy_type(declared.value_type())
                                    .and_then(|payload| state.option_type(payload))
                            }
                            _ => state.copy_type(declared.value_type()),
                        };
                        let Some(value_type) = value_type else { return };
                        (Target::ModelField(field), value_type)
                    }
                    (None, [end]) => {
                        if !state.charge(
                            1,
                            name.len()
                                .saturating_add(size_of::<ValueType>() + size_of::<Target>()),
                        ) {
                            return;
                        }
                        let Ok((
                            NodeKind::Navigate {
                                relationship, near, ..
                            },
                            value_type,
                        )) = super::super::state_model::navigation(end, reference, exact)
                        else {
                            continue;
                        };
                        (Target::RelationshipEnd(relationship, near), value_type)
                    }
                    _ => continue,
                };
                let Some(value_type) = state.retained_type(value_type) else {
                    return;
                };
                if !add_projected_candidate(
                    state,
                    &mut scope,
                    name,
                    target,
                    ResolvedDeclarationType::AdmittedValue(value_type),
                ) {
                    return;
                }
            }
            state.scope = Some(scope);
        });
    }

    pub(super) fn observe_record_initializer(
        &self,
        (record, owner): (&NameForm, &filament_exact::NodeKey),
        (declared, written): (&[FieldDeclaration], &[(String, FieldInitializer)]),
        (index, ordinal, initializer): (usize, usize, FieldInitializer),
    ) {
        let Some(query) = self.authoring() else {
            return;
        };
        query.with_state(|state| {
            if !state.charge(1, 0) {
                return;
            }
            let Some(span) = state
                .record_field_tokens
                .get(&(record.span.start, ordinal))
                .copied()
            else {
                return;
            };
            if query.kind() == AuthoringQueryKind::Navigation {
                let actual = declared[index].name();
                if state.charge(0, size_of::<(Span, Target)>().saturating_add(actual.len())) {
                    state.uses.push((
                        span,
                        Target::RecordField(filament_checked::node::RecordField::new(
                            owner.clone(),
                            actual,
                        )),
                    ));
                }
                return;
            }
            if !query.contains(span)
                || !state.ambiguous.is_empty()
                || !state.admits(LayerForm::ValueConstruct)
                || !state.charge(1, size_of::<ScopeObservation>())
            {
                return;
            }
            let mut scope = ScopeObservation {
                region: span,
                replacement: span,
                candidates: Vec::new(),
            };
            for member in declared {
                if !state.charge(1, 0) {
                    return;
                }
                if matches!(initializer, FieldInitializer::Null)
                    && member.presence() != Presence::Optional
                {
                    continue;
                }
                let mut used = false;
                for (written_ordinal, (spelling, _)) in written.iter().enumerate() {
                    if !state.charge(1, 0) {
                        return;
                    }
                    if written_ordinal != ordinal && spelling == member.name() {
                        used = true;
                        break;
                    }
                }
                let spelling = member.name();
                if !used
                    && !(state.charge(0, spelling.len())
                        && add_candidate(state, &mut scope, spelling, || {
                            Target::RecordField(filament_checked::node::RecordField::new(
                                owner.clone(),
                                spelling,
                            ))
                        }))
                {
                    return;
                }
            }
            state.scope = Some(scope);
        });
    }

    #[implements("FSpec-FR-303-AC-4")]
    pub(super) fn observe_name(
        &self,
        name: &NameForm,
        resolved: &Result<NodeDraft, SemanticCheckRefusal>,
    ) {
        let Some(query) = self.authoring() else {
            return;
        };
        match resolved {
            Ok(node) => match &node.kind {
                NodeKind::Local(slot) => {
                    if let Some(local) = self.locals.iter().rev().find(|entry| entry.slot == *slot)
                    {
                        query.record_use(name.span, || authoring_binder(local));
                    }
                }
                NodeKind::UnionValue {
                    declaration,
                    member,
                    ..
                } => {
                    query.record_use(name.span, || {
                        Target::UnionMember(declaration.clone(), *member)
                    });
                }
                _ => {}
            },
            Err(refusal)
                if matches!(
                    refusal.cause.as_ref(),
                    CheckCause::MissingName(_) | CheckCause::MissingQualifiedName(_)
                ) =>
            {
                query.unbound(name.span);
            }
            Err(_) => {}
        }
    }

    pub(super) fn observe_application(
        &self,
        name: &NameForm,
        target: impl FnOnce(&mut State) -> Option<Target>,
    ) {
        let Some(query) = self.authoring() else {
            return;
        };
        if query.kind() == AuthoringQueryKind::Navigation {
            query.with_state(|state| {
                if state.charge(1, size_of::<(Span, Target)>()) {
                    if let Some(target) = target(state) {
                        state.uses.push((name.span, target));
                    }
                }
            });
        }
    }

    pub(super) fn observe_missing_call(&self, name: &NameForm, refusal: &SemanticCheckRefusal) {
        if matches!(
            refusal.cause.as_ref(),
            CheckCause::MissingName(_) | CheckCause::MissingQualifiedName(_)
        ) {
            if let Some(query) = self.authoring() {
                query.unbound(name.span);
            }
        }
    }

    #[implements("FSpec-FR-303-AC-5")]
    pub(super) fn observe_scope(&self, expression: &ExprNode, location: &Location) {
        let Some(query) = self.authoring() else {
            return;
        };
        if query.kind() != AuthoringQueryKind::Completion {
            return;
        }
        let name = match expression {
            ExprNode::Name(name) | ExprNode::Call { name, .. } => Some(name),
            _ => None,
        };
        let Some(span) = name
            .map(|name| name.span)
            .or_else(|| self.authoring_spans?.span_at(location))
        else {
            return;
        };
        if !query.contains(span) && query.position() >= span.start {
            return;
        }
        query.with_state(|state| {
            if !state.ambiguous.is_empty() || state.profile.is_none() {
                return;
            }
            if state
                .scope
                .as_ref()
                .is_some_and(|scope| scope.region.end - scope.region.start <= span.end - span.start)
            {
                return;
            }
            if !state.charge(1, size_of::<ScopeObservation>()) {
                return;
            }
            let point = query.position();
            let replacement = if point < span.start {
                let Some(gap) = query.source().text().get(point..span.start) else {
                    return;
                };
                if !gap
                    .chars()
                    .all(|character| state.charge(1, 0) && character.is_whitespace())
                {
                    return;
                }
                Span {
                    start: point,
                    end: point,
                }
            } else if name.is_some() || state.token_at_query == Some(span) {
                span
            } else {
                return;
            };
            let mut scope = ScopeObservation {
                region: span,
                replacement,
                candidates: Vec::new(),
            };
            if let Some((prefix, _)) = name.and_then(|name| name.name.rsplit_once("::")) {
                self.qualified_candidates(prefix, expression, location, state, &mut scope);
            } else {
                self.unqualified_candidates(expression, location, state, &mut scope);
            }
            state.scope = Some(scope);
        });
    }

    fn unqualified_candidates(
        &self,
        expression: &ExprNode,
        location: &Location,
        state: &mut State,
        scope: &mut ScopeObservation,
    ) {
        if !matches!(expression, ExprNode::Call { .. }) {
            for &index in self.local_names.values() {
                let local = &self.locals[index];
                if !state.charge(1, 0) {
                    return;
                }
                if local.kind == LocalKind::Parameter
                    && (state
                        .readable_parameters
                        .get(&local.location)
                        .is_some_and(|readable| !readable.contains(&local.slot))
                        || local.name.starts_with(' '))
                {
                    continue;
                }
                if !add_candidate(state, scope, &local.name, || authoring_binder(local)) {
                    return;
                }
            }
        }
        if matches!(expression, ExprNode::Name(_)) {
            return;
        }
        let arity = match expression {
            ExprNode::Call { arguments, .. } => Some(arguments.len()),
            _ => None,
        };
        for (index, signature) in self.signatures.as_slice().iter().enumerate() {
            if !state.charge(1, 0) {
                return;
            }
            let Some((winning, _)) = self.signatures.callable(&signature.name) else {
                continue;
            };
            let form = if state.predicates.contains(&index) {
                LayerForm::NamedPredicateCall
            } else {
                LayerForm::ValueConstruct
            };
            if winning == index
                && arity.is_none_or(|arity| signature.parameters.len() == arity)
                && state.admits(form)
                && !add_candidate(state, scope, &signature.name, || Target::Function(index))
            {
                return;
            }
        }
        if !state.admits(LayerForm::ValueConstruct) {
            return;
        }
        for spelling in self.scope.index.types.keys() {
            if !state.charge(1, 0) {
                return;
            }
            if spelling.contains("::") || self.signatures.callable(spelling).is_some() {
                continue;
            }
            let [filament_exact::ValueType::Composite(key)] =
                self.source_scope().named_types(spelling)
            else {
                continue;
            };
            let Some(CompositeShape::Tuple(positions)) = self
                .scope
                .types()
                .composite(key, self.bounds(), self.storage())
                .ok()
                .flatten()
                .map(|declaration| declaration.shape())
            else {
                continue;
            };
            let Ok(Application::Tuple { declaration, .. }) = Application::resolve(
                self,
                spelling,
                arity.unwrap_or(positions.len()),
                None,
                location,
            ) else {
                continue;
            };
            if !add_candidate(state, scope, spelling, || {
                Target::TupleConstructor(declaration)
            }) {
                return;
            }
        }
    }

    fn qualified_candidates(
        &self,
        prefix: &str,
        expression: &ExprNode,
        location: &Location,
        state: &mut State,
        scope: &mut ScopeObservation,
    ) {
        let mut names = BTreeMap::new();
        if let Some(members) = self.scope.index.enum_members.get(prefix) {
            for name in members.keys() {
                if !state.charge(1, size_of::<(&str, Option<&NodeKey>)>()) {
                    return;
                }
                names.insert(name.as_str(), None);
            }
        }
        for ty in self.source_scope().named_types(prefix) {
            if let filament_exact::ValueType::Composite(node) = ty {
                if let Ok(Some(union)) = super::super::sum_case::UnionRef::declared(
                    self.scope.types(),
                    node.clone(),
                    super::super::exact_ops::Exact::new(self.bounds(), self.storage()),
                ) {
                    for name in union.member_names() {
                        if !state.charge(1, size_of::<(&str, Option<&NodeKey>)>()) {
                            return;
                        }
                        names.insert(name, None);
                    }
                }
            }
        }
        let (alias, suffix) = prefix
            .split_once("::")
            .map_or((prefix, None), |(alias, path)| (alias, Some(path)));
        if let Some(import) = self.imported(alias) {
            for (name, node) in import.view.exports() {
                if !state.charge(1, 0) {
                    return;
                }
                let name = match suffix {
                    Some(suffix) => {
                        let Some(name) = name
                            .strip_prefix(suffix)
                            .and_then(|name| name.strip_prefix("::"))
                        else {
                            continue;
                        };
                        name
                    }
                    None => name,
                };
                if name.contains("::") {
                    continue;
                }
                if !state.charge(1, size_of::<(&str, Option<&NodeKey>)>()) {
                    return;
                }
                names.insert(name, Some(node));
            }
        }
        let arity = match expression {
            ExprNode::Call { arguments, .. } => Some(arguments.len()),
            _ => None,
        };
        if arity.is_some() && !state.admits(LayerForm::ValueConstruct) {
            return;
        }
        for (member, exported) in names {
            if !state.charge(
                1,
                prefix.len().saturating_add(member.len()).saturating_add(2),
            ) {
                return;
            }
            let spelling = format!("{prefix}::{member}");
            if arity.is_some() && Application::is_intrinsic(&spelling) {
                continue;
            }
            let winner =
                resolve_with_import(self, &spelling, location, Some(exported.is_some()), || {
                    Ok(())
                });
            let target = match winner {
                Ok(ResolvedTarget::UnionMember(union))
                    if union.admit_shape(arity, location).is_ok() =>
                {
                    Some(union.authoring_target())
                }
                Ok(ResolvedTarget::Value(())) => match arity {
                    Some(arity) => Application::resolve_with_import(
                        self,
                        &spelling,
                        arity,
                        None,
                        location,
                        Some(exported),
                    )
                    .ok()
                    .and_then(|application| application.authoring_target(self, &spelling, state)),
                    None => {
                        let mut members = self.scope.enum_members_named(&spelling);
                        match (members.next(), members.next()) {
                            (Some((owner, member)), None) => {
                                Some(Target::EnumCase(owner.declaration.key(), member.member()))
                            }
                            _ => None,
                        }
                    }
                },
                _ => None,
            };
            if let Some(target) = target {
                if !add_candidate(state, scope, &spelling, || target) {
                    return;
                }
            }
        }
    }
}

fn authoring_binder(local: &Local) -> Target {
    if local.kind == LocalKind::Parameter {
        if let ExpressionOwner::Measure { function, index } = &local.location.origin {
            return Target::Binder(binding_site(
                &super::super::body_location(*index, function),
                local.slot,
            ));
        }
    }
    Target::Binder(binding_site(&local.location, local.slot))
}

fn add_projected_candidate(
    state: &mut State,
    scope: &mut ScopeObservation,
    spelling: &str,
    target: Target,
    value_type: ResolvedDeclarationType,
) -> bool {
    if !state.charge(
        1,
        size_of::<CandidateObservation>().saturating_add(spelling.len()),
    ) {
        return false;
    }
    scope.candidates.push(CandidateObservation {
        spelling: spelling.to_owned(),
        target,
        admitted_type: Some(value_type),
    });
    true
}

fn add_candidate(
    state: &mut State,
    scope: &mut ScopeObservation,
    spelling: &str,
    target: impl FnOnce() -> Target,
) -> bool {
    if !state.charge(
        1,
        size_of::<CandidateObservation>().saturating_add(spelling.len()),
    ) {
        return false;
    }
    scope.candidates.push(CandidateObservation {
        spelling: spelling.to_owned(),
        target: target(),
        admitted_type: None,
    });
    true
}
