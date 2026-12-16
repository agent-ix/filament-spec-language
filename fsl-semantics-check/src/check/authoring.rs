// SPDX-License-Identifier: AGPL-3.0-or-later
//! Declaration identity and query-local observations of a source check.

use std::collections::{BTreeMap, BTreeSet};
use std::mem::size_of;
use std::sync::{Arc, Mutex};

use filament_checked::key::DeclarationKey;
use filament_checked::node::{EndSide, RecordField};
use filament_exact::{Cancel, EffectiveId, NodeKey, ValueType};
use filament_semantic_value::declaration::FieldRef;
use filament_semantic_value::location::ExpressionLocation;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure, OutputAdmissionLimits};
use fsl_foundation::source::provenance::{RawSourceRef, SourceRegion};
use fsl_foundation::{Source, Span};
use ix_trace_rs::implements;

use super::claims::BinderSite;
use super::node_key::{BindingValue, BodyTerm, GroupMember, LeafTerm, MemberTerm};
use super::{BuiltinScalar, SourceCheckedGraph};

/// The actual declaration selected by the checker at an authored use site.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum AuthoringDeclarationIdentity {
    /// A node and its original checked source occurrence.
    Checked(OccurrenceKey),
    /// A transparent alias has an admitted source row and no graph node.
    SourceAlias {
        /// The source unit that declares the alias.
        source: RawSourceRef,
        /// The assigned row in this request's assembled alias table.
        index: usize,
    },
    /// An authored enum case selected by its admitted nominal identity.
    EnumCase {
        /// The declaration node of its enumeration.
        enumeration: NodeKey,
        /// The admitted case of that enumeration.
        member: NodeKey,
    },
    /// An authored union member selected by its admitted nominal identity.
    UnionMember {
        /// The settled union declaration node.
        union: NodeKey,
        /// The admitted member of that union.
        member: NodeKey,
    },
    /// A record field identified by its checked record and member name.
    RecordField(RecordField),
    /// The field declaration selected by the effective object type.
    ModelField(FieldRef),
    /// An admitted operation on its actual declaring object type.
    ModelOperation {
        /// The effective identity of the declaring object.
        owner: EffectiveId,
        /// The declared operation selected by dispatch.
        member: String,
    },
    /// An admitted relationship end selected from the receiver type.
    RelationshipEnd {
        /// The admitted relationship declaration.
        relationship: DeclarationKey,
        /// The end named by the receiver.
        near: EndSide,
    },
    /// An admitted model owner without a source graph occurrence.
    ModelObject(EffectiveId),
    /// An admitted relationship owner without a source graph occurrence.
    ModelRelationship(DeclarationKey),
}

/// The established semantic type or callable signature of an admitted name.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ResolvedDeclarationType {
    /// The checked type node of a value, type or other typed name.
    SemanticType(NodeKey),
    /// The checker’s resolved value type where the graph has no corresponding type node.
    AdmittedValue(ValueType),
    /// A callable signature that retains the checker’s types directly.
    AdmittedCallable {
        /// Resolved parameter types in declaration order.
        parameters: Vec<ValueType>,
        /// The operation’s resolved result type.
        result: ValueType,
    },
    /// An admitted callable signature.
    Callable {
        /// Checked parameter types in declaration order.
        parameters: Vec<NodeKey>,
        /// Checked result type.
        result: NodeKey,
    },
}

/// One declaration admitted by the checker at the requested position.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedCompletion {
    /// The exact accepted source spelling at this lookup site.
    pub spelling: String,
    /// Identity of the selected declaration.
    pub declaration: AuthoringDeclarationIdentity,
    /// Identity of the declaration that owns it.
    pub owner: AuthoringDeclarationIdentity,
    /// The type settled by the check that produced this candidate.
    pub resolved_type: ResolvedDeclarationType,
}

/// The declarations admitted at a position and its exact original byte edit.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompletionAnswer {
    /// The owned replacement span, including a qualifier when it is written.
    pub replacement: Span,
    /// The complete admitted candidate set in stable order.
    pub candidates: Vec<CheckedCompletion>,
}

/// The profile context chosen by the actual checker for a position.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum PositionProfile {
    /// A position whose actual checker view uses an admitted profile.
    Scoped {
        /// The profile family governing the lookup.
        effective: String,
        /// The source header identity admitted as its provider.
        provider: String,
    },
    /// A declaration namespace independent of a governing body profile.
    Independent,
}

/// The facts an editor requests of one check.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AuthoringQueryKind {
    /// Select a declaration and its authored reference spans.
    Navigation,
    /// Enumerate the current site's admitted declarations.
    Completion,
}

/// A settled authoring observation, with positions under their original sources.
#[derive(Debug)]
pub enum AuthoringQueryOutput {
    /// There is no checked semantic view of the position.
    Unavailable,
    /// The checker confirms the position has no binding.
    Unbound,
    /// More than one distinct admitted profile can supply this view.
    AmbiguousProfiles(Vec<PositionProfile>),
    /// A bound declaration with its exact source locations.
    Navigation {
        /// The selected declaration.
        declaration: AuthoringDeclarationIdentity,
        /// The original token of that declaration.
        definition: SourceRegion,
        /// References in the requested document.
        references: Vec<SourceRegion>,
    },
    /// The complete admitted candidate set, in stable order.
    Completion(CompletionAnswer),
}

/// Bounded observation belonging to a single retained request.
#[derive(Clone, Debug)]
pub struct AuthoringObservation(Arc<Observation>);

#[derive(Debug)]
struct Observation {
    source: Source,
    position: usize,
    kind: AuthoringQueryKind,
    state: Mutex<State>,
}

#[derive(Debug)]
pub(crate) struct State {
    cancel: Cancel,
    counted_polls: u64,
    budget: OutputAdmission,
    limit: Option<OutputAdmissionFailure>,
    pub(crate) uses: Vec<(Span, Target)>,
    pub(crate) definitions: BTreeMap<Target, Span>,
    pub(crate) scope: Option<ScopeObservation>,
    pub(crate) type_site: Option<Span>,
    pub(crate) governing_layer: Option<crate::value::layer::HeaderLayer>,
    profile: Option<PositionProfile>,
    pub(crate) ambiguous: Vec<PositionProfile>,
    pub(crate) binders: BTreeMap<BinderSite, OccurrenceKey>,
    pub(crate) formal_tokens: BTreeMap<(usize, usize), Span>,
    pub(crate) record_field_tokens: BTreeMap<(usize, usize), Span>,
    pub(crate) dispatch_tokens: BTreeMap<(usize, usize), Span>,
    pub(crate) supplemental_dispatch: Vec<filament_checked::model::dispatch::DispatchOperation>,
    pub(crate) incomplete_dispatch: bool,
    pub(crate) foreign_definitions: BTreeMap<(RawSourceRef, NodeKey), Span>,
    pub(crate) alias_types: BTreeMap<usize, NodeKey>,
    pub(crate) predicates: BTreeSet<usize>,
    identifier_at_query: bool,
    pub(crate) token_at_query: Option<Span>,
    pub(crate) unbound: bool,
    pub(crate) output: Option<AuthoringQueryOutput>,
}

/// A binding selected by resolution before the corresponding node has settled.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) enum Target {
    Function(usize),
    Binder(BinderSite),
    Imported(RawSourceRef, NodeKey),
    SourceAlias(usize),
    EnumCase(NodeKey, NodeKey),
    UnionMember(NodeKey, usize),
    RecordField(RecordField),
    ModelField(FieldRef),
    ModelOperation(EffectiveId, String),
    RelationshipEnd(DeclarationKey, EndSide),
    TupleConstructor(NodeKey),
    Declaration(NodeKey),
}

#[derive(Debug)]
pub(crate) struct ScopeObservation {
    pub(crate) region: Span,
    pub(crate) replacement: Span,
    pub(crate) candidates: Vec<CandidateObservation>,
}

#[derive(Debug)]
pub(crate) struct CandidateObservation {
    pub(crate) spelling: String,
    pub(crate) target: Target,
    pub(crate) admitted_type: Option<ResolvedDeclarationType>,
}

impl AuthoringObservation {
    /// Start the single output owner used by this query's observation and answer.
    pub fn new(
        source: Source,
        position: usize,
        kind: AuthoringQueryKind,
        limits: OutputAdmissionLimits,
        cancel: Cancel,
    ) -> Self {
        Self(Arc::new(Observation {
            source,
            position,
            kind,
            state: Mutex::new(State {
                cancel,
                counted_polls: 0,
                budget: OutputAdmission::new(limits),
                limit: None,
                uses: Vec::new(),
                definitions: BTreeMap::new(),
                scope: None,
                type_site: None,
                governing_layer: None,
                profile: None,
                ambiguous: Vec::new(),
                binders: BTreeMap::new(),
                formal_tokens: BTreeMap::new(),
                record_field_tokens: BTreeMap::new(),
                dispatch_tokens: BTreeMap::new(),
                supplemental_dispatch: Vec::new(),
                incomplete_dispatch: false,
                foreign_definitions: BTreeMap::new(),
                alias_types: BTreeMap::new(),
                predicates: BTreeSet::new(),
                identifier_at_query: false,
                token_at_query: None,
                unbound: false,
                output: None,
            }),
        }))
    }

    /// Take the original owner denial or the settled checked output.
    pub fn finish(
        &self,
    ) -> Result<(Option<PositionProfile>, AuthoringQueryOutput), OutputAdmissionFailure> {
        let mut state = self.0.state.lock().expect("authoring state lock");
        if let Some(limit) = state.limit {
            return Err(limit);
        }
        let output = state.output.take().unwrap_or_else(|| {
            if !state.ambiguous.is_empty() {
                AuthoringQueryOutput::AmbiguousProfiles(std::mem::take(&mut state.ambiguous))
            } else if state.unbound && self.0.kind == AuthoringQueryKind::Navigation {
                AuthoringQueryOutput::Unbound
            } else {
                AuthoringQueryOutput::Unavailable
            }
        });
        Ok((state.profile.take(), output))
    }

    /// Polls belonging to output preparation while a front-end work count was active.
    pub fn counted_polls(&self) -> u64 {
        self.0
            .state
            .lock()
            .expect("authoring state lock")
            .counted_polls
    }

    /// Admit existing source-location traversal for the query before doing it.
    pub fn admit_source_work(&self) -> bool {
        self.with_state(|state| state.charge(1, 0)).unwrap_or(false)
    }

    /// Reserve the facade's final source projection in the original output owner.
    pub fn admit_projection(&self, work: u64, bytes: usize) -> Result<(), OutputAdmissionFailure> {
        self.with_state(|state| state.charge(work, bytes));
        self.0
            .state
            .lock()
            .expect("authoring state lock")
            .limit
            .map_or(Ok(()), Err)
    }

    /// The exact byte point supplied with this query.
    pub fn byte_offset(&self) -> usize {
        self.0.position
    }

    /// Require a checker-confirmed result for a potential name token.
    pub fn identifier_at_query(&self) {
        self.with_state(|state| {
            if state.charge(1, 0) {
                state.identifier_at_query = true;
            }
        });
    }

    /// Record the original significant token at the checked cursor.
    pub fn token_at_query(&self, token: Span) {
        self.with_state(|state| {
            if state.charge(1, 0) {
                state.token_at_query = Some(token);
            }
        });
    }

    /// Keep an authored function's identifier token under its actual declaration slot.
    pub fn function_definition(&self, index: usize, token: Span) {
        self.definition(Target::Function(index), token);
    }

    /// Keep the exact name token for an authored function's parameter slot.
    pub fn formal_definition(&self, function: usize, slot: usize, token: Span) {
        self.with_state(|state| {
            if state.charge(1, size_of::<((usize, usize), Span)>()) {
                state.formal_tokens.insert((function, slot), token);
            }
        });
    }

    /// Keep a record declaration or initializer's field token by its written slot.
    pub fn record_field_token(&self, record: Span, position: usize, token: Span) {
        if self.kind() == AuthoringQueryKind::Navigation || self.contains(token) {
            self.with_state(|state| {
                if state.charge(1, size_of::<((usize, usize), Span)>()) {
                    state
                        .record_field_tokens
                        .insert((record.start, position), token);
                }
            });
        }
    }

    /// Keep the dispatch member token keyed by the original postfix locus.
    pub fn dispatch_token(&self, postfix: Span, member: Span) {
        if self.kind() == AuthoringQueryKind::Navigation || self.contains(member) {
            self.with_state(|state| {
                if state.charge(1, size_of::<((usize, usize), Span)>()) {
                    state
                        .dispatch_tokens
                        .insert((postfix.start, postfix.end), member);
                }
            });
        }
    }

    pub(crate) fn record_field_definition(
        &self,
        record: Span,
        position: usize,
        owner: &NodeKey,
        name: &str,
    ) {
        if self.kind() != AuthoringQueryKind::Navigation {
            return;
        }
        self.with_state(|state| {
            if !state.charge(1, 0) {
                return;
            }
            if let Some(token) = state
                .record_field_tokens
                .get(&(record.start, position))
                .copied()
            {
                if state.charge(0, size_of::<(Target, Span)>().saturating_add(name.len())) {
                    state.definitions.insert(
                        Target::RecordField(RecordField::new(owner.clone(), name)),
                        token,
                    );
                }
            }
        });
    }

    /// Keep a library's own token under the declaration settled by that library check.
    pub fn imported_function_definition(
        &self,
        graph: &SourceCheckedGraph,
        index: usize,
        token: Span,
    ) {
        let Some(node) = graph.function_identity_at(index) else {
            return;
        };
        self.with_state(|state| {
            if state.charge(1, size_of::<((RawSourceRef, NodeKey), Span)>()) {
                state
                    .foreign_definitions
                    .insert((graph.source().clone(), node), token);
            }
        });
    }

    pub(crate) fn source(&self) -> &Source {
        &self.0.source
    }

    pub(crate) fn position(&self) -> usize {
        self.0.position
    }

    /// The requested answer kind, used to skip unrelated source capture.
    pub fn kind(&self) -> AuthoringQueryKind {
        self.0.kind
    }

    pub(crate) fn contains(&self, span: Span) -> bool {
        span.start <= self.position() && self.position() < span.end
    }

    pub(crate) fn with_state<R>(&self, action: impl FnOnce(&mut State) -> R) -> Option<R> {
        let mut state = self.0.state.lock().expect("authoring state lock");
        if state.stopped() {
            return None;
        }
        Some(action(&mut state))
    }

    #[implements("FSpec-FR-303-AC-4")]
    pub(crate) fn record_use(&self, span: Span, target: impl FnOnce() -> Target) {
        if self.kind() == AuthoringQueryKind::Navigation {
            self.with_state(|state| {
                if state.charge(1, size_of::<(Span, Target)>()) {
                    state.uses.push((span, target()));
                }
            });
        }
    }

    pub(crate) fn independent_context(&self, span: Span) {
        if self.contains(span) {
            self.with_state(|state| state.independent_profile());
        }
    }

    pub(crate) fn unbound(&self, span: Span) {
        if self.contains(span) {
            self.with_state(|state| {
                if state.charge(1, 0) {
                    state.unbound = true;
                }
            });
        }
    }

    pub(crate) fn context(
        &self,
        span: Span,
        authored: &fsl_foundation::selection::AuthoredProfileSelection,
        derived: bool,
        headers: &[fsl_foundation::selection::AuthoredProfileSelection],
    ) {
        use crate::value::layer::HeaderLayer;
        if !self.contains(span) {
            return;
        }
        self.with_state(|state| {
            if !state.charge(1, 0) {
                return;
            }
            let selected = authored.selection.identity.as_str();
            let governing = if derived {
                HeaderLayer::ModelComplete.identity()
            } else {
                selected
            };
            state.governing_layer = HeaderLayer::from_identity(governing);
            state.profile = None;
            state.ambiguous.clear();
            if !derived {
                state.profile = state.scoped_profile(governing, selected);
                return;
            }
            let mut providers = BTreeSet::new();
            for header in headers {
                if !state.charge(1, 0) {
                    return;
                }
                let provider = header.selection.identity.as_str();
                let Some(layer) = HeaderLayer::from_identity(provider) else {
                    continue;
                };
                if includes_layer(layer, HeaderLayer::ModelComplete) {
                    if !state.charge(0, size_of::<&str>()) {
                        return;
                    }
                    providers.insert(provider);
                }
            }
            if providers.len() == 1 {
                state.profile = providers
                    .first()
                    .and_then(|provider| state.scoped_profile(governing, provider));
            } else if providers.is_empty() {
                state.governing_layer = None;
            } else {
                for provider in providers {
                    let Some(context) = state.scoped_profile(governing, provider) else {
                        return;
                    };
                    state.ambiguous.push(context);
                }
            }
        });
    }

    pub(crate) fn definition(&self, target: Target, span: Span) {
        self.definition_with(span, || target);
    }

    pub(crate) fn definition_with(&self, span: Span, target: impl FnOnce() -> Target) {
        self.with_state(|state| {
            if state.charge(1, size_of::<(Target, Span)>()) {
                state.definitions.insert(target(), span);
            }
        });
    }

    pub(crate) fn alias(
        &self,
        index: usize,
        span: Span,
        package: &str,
        value: &filament_exact::ValueType,
    ) {
        use filament_exact::ValueType;
        let scalar = match value {
            ValueType::Boolean => Some(BuiltinScalar::Boolean),
            ValueType::Integer => Some(BuiltinScalar::Integer),
            ValueType::String => Some(BuiltinScalar::String),
            _ => None,
        };
        self.definition(Target::SourceAlias(index), span);
        self.with_state(|state| {
            if !state.charge(1, size_of::<(usize, NodeKey)>()) {
                return;
            }
            let key = match value {
                ValueType::Composite(key) => Some(key.clone()),
                _ => scalar.and_then(|scalar| super::builtin_scalar_type_key(package, scalar).ok()),
            };
            if let Some(key) = key {
                state.alias_types.insert(index, key);
            }
        });
    }

    pub(crate) fn seal_unions(&self, settled: &BTreeMap<NodeKey, NodeKey>) {
        self.with_state(|state| {
            let remap = |target: &mut Target| {
                if let Target::UnionMember(node, _) | Target::Declaration(node) = target {
                    if let Some(key) = settled.get(node) {
                        *node = key.clone();
                    }
                }
            };
            for (mut target, span) in std::mem::take(&mut state.definitions) {
                if !state.charge(1, size_of::<(Target, Span)>()) {
                    return;
                }
                remap(&mut target);
                state.definitions.insert(target, span);
            }
            for (_, target) in &mut state.uses {
                remap(target);
            }
            if let Some(scope) = &mut state.scope {
                for candidate in &mut scope.candidates {
                    remap(&mut candidate.target);
                }
            }
            for ty in state.alias_types.values_mut() {
                if let Some(key) = settled.get(ty) {
                    *ty = key.clone();
                }
            }
        });
    }

    #[implements("FSpec-FR-303-AC-4", "FSpec-FR-303-AC-5")]
    pub(crate) fn settle(&self, graph: &SourceCheckedGraph) {
        self.with_state(|state| {
            if !state.ambiguous.is_empty() || state.limit.is_some() {
                return;
            }
            state.output = match self.kind() {
                AuthoringQueryKind::Navigation => self.navigation(state, graph),
                AuthoringQueryKind::Completion => self.completion(state, graph),
            };
        });
    }

    fn navigation(
        &self,
        state: &mut State,
        graph: &SourceCheckedGraph,
    ) -> Option<AuthoringQueryOutput> {
        let source = self.source().reference();
        let mut target = None;
        for index in 0..state.uses.len() {
            if !state.charge(1, 0) {
                return None;
            }
            let (span, found) = &state.uses[index];
            if self.contains(*span) {
                target = Some(found.clone());
                break;
            }
        }
        if target.is_none() {
            if !state.charge(
                u64::try_from(state.definitions.len()).unwrap_or(u64::MAX),
                0,
            ) {
                return None;
            }
            target = state
                .definitions
                .iter()
                .find_map(|(target, span)| self.contains(*span).then(|| target.clone()));
            if matches!(
                target,
                Some(
                    Target::SourceAlias(_)
                        | Target::EnumCase(_, _)
                        | Target::UnionMember(_, _)
                        | Target::RecordField(_)
                        | Target::ModelField(_)
                        | Target::ModelOperation(_, _)
                        | Target::Declaration(_)
                )
            ) {
                state.independent_profile();
            }
        }
        let Some(target) = target else {
            return Some(if state.identifier_at_query && !state.unbound {
                AuthoringQueryOutput::Unavailable
            } else {
                AuthoringQueryOutput::Unbound
            });
        };
        state.profile.as_ref()?;
        if !state.charge(1, size_of::<SourceRegion>()) {
            return None;
        }
        let resolved = resolve_target(state, graph, &target, false)?;
        let (owner, span) = match &target {
            Target::Imported(owner, node) => (
                owner,
                *state
                    .foreign_definitions
                    .get(&(owner.clone(), node.clone()))?,
            ),
            _ => (source, *state.definitions.get(&target)?),
        };
        let definition = source_region(owner, span)?;
        let mut references = Vec::new();
        for index in 0..state.uses.len() {
            if !state.charge(1, 0) {
                return None;
            }
            let (span, found) = &state.uses[index];
            if found == &target {
                let span = *span;
                if !state.charge(1, size_of::<SourceRegion>()) {
                    return None;
                }
                references.push(source_region(source, span)?);
            }
        }
        if !state.charge(sort_work(references.len()), 0) {
            return None;
        }
        references.sort_unstable();
        references.dedup();
        Some(AuthoringQueryOutput::Navigation {
            declaration: resolved.declaration,
            definition,
            references,
        })
    }

    fn completion(
        &self,
        state: &mut State,
        graph: &SourceCheckedGraph,
    ) -> Option<AuthoringQueryOutput> {
        state.profile.as_ref()?;
        let scope = state.scope.take()?;
        let mut candidates = Vec::new();
        for CandidateObservation {
            spelling,
            target,
            admitted_type,
        } in scope.candidates
        {
            if !state.charge(1, size_of::<CheckedCompletion>()) {
                return None;
            }
            let resolved = resolve_target(state, graph, &target, admitted_type.is_none())?;
            candidates.push(CheckedCompletion {
                spelling,
                declaration: resolved.declaration,
                owner: resolved.owner,
                resolved_type: admitted_type.or(resolved.resolved_type)?,
            });
        }
        if !state.charge(sort_work(candidates.len()), 0) {
            return None;
        }
        candidates.sort_unstable_by(|left, right| {
            (&left.spelling, &left.declaration).cmp(&(&right.spelling, &right.declaration))
        });
        candidates.dedup();
        Some(AuthoringQueryOutput::Completion(CompletionAnswer {
            replacement: scope.replacement,
            candidates,
        }))
    }
}

fn sort_work(length: usize) -> u64 {
    let length = u64::try_from(length).unwrap_or(u64::MAX);
    length.saturating_mul(u64::from(u64::BITS - length.leading_zeros()))
}

fn source_region(source: &RawSourceRef, span: Span) -> Option<SourceRegion> {
    SourceRegion::new(
        source.clone(),
        u64::try_from(span.start).ok()?,
        u64::try_from(span.end).ok()?,
    )
    .ok()
}

struct Resolved {
    declaration: AuthoringDeclarationIdentity,
    owner: AuthoringDeclarationIdentity,
    resolved_type: Option<ResolvedDeclarationType>,
}

fn resolve_target(
    state: &mut State,
    graph: &SourceCheckedGraph,
    target: &Target,
    materialize_type: bool,
) -> Option<Resolved> {
    use AuthoringDeclarationIdentity::{Checked, EnumCase, SourceAlias, UnionMember};
    use ResolvedDeclarationType::{Callable, SemanticType};
    let (declaration, owner, resolved_type) = match target {
        Target::Function(index) => {
            let node = graph.function_identity_at(*index)?;
            let declaration = Checked(declaration_occurrence(graph, &node)?);
            let resolved_type = materialize_type
                .then(|| callable(state, graph, &node))
                .flatten();
            (declaration.clone(), declaration, resolved_type)
        }
        Target::Imported(source, node) => {
            let mut owner = None;
            for imported in graph.imported_graphs() {
                if !state.charge(1, 0) {
                    return None;
                }
                if imported.source() == source {
                    owner = Some(imported);
                    break;
                }
            }
            let graph = owner?;
            let declaration = Checked(declaration_occurrence(graph, node)?);
            let resolved_type = materialize_type
                .then(|| callable(state, graph, node))
                .flatten();
            (declaration.clone(), declaration, resolved_type)
        }
        Target::Binder(site) => {
            use super::family::OccurrenceRole;
            let key = state.binders.get(site)?;
            let (owner, role) = match &site.binder.origin {
                filament_semantic_value::location::ExpressionOwner::Body { index, .. }
                | filament_semantic_value::location::ExpressionOwner::Measure { index, .. } => (
                    graph.function_identity_at(*index)?,
                    OccurrenceRole::Declaration,
                ),
                filament_semantic_value::location::ExpressionOwner::StateClause {
                    index, ..
                } => (
                    graph
                        .checked()
                        .state_clauses()
                        .get(*index)?
                        .identity()
                        .clone(),
                    OccurrenceRole::Claim,
                ),
                _ => return None,
            };
            let origin = graph.occurrences.first_origin(&owner, role, |_| true)?;
            let ty = graph
                .semantic_graph()
                .node(key.node().clone())?
                .semantic_type()?;
            (
                Checked(key.clone()),
                Checked(OccurrenceKey::new(owner, origin)),
                Some(SemanticType(ty)),
            )
        }
        Target::EnumCase(enumeration, member) => (
            EnumCase {
                enumeration: enumeration.clone(),
                member: member.clone(),
            },
            Checked(declaration_occurrence(graph, enumeration)?),
            Some(SemanticType(enumeration.clone())),
        ),
        Target::UnionMember(declared, index) => {
            let union = graph
                .semantic_graph()
                .composite_node(declared)
                .unwrap_or(declared)
                .clone();
            let BodyTerm::Aggregate(group) = graph.semantic_graph().node(union.clone())?.body()
            else {
                return None;
            };
            let MemberTerm::Binding(binding) = group.members.get(*index)? else {
                return None;
            };
            let member = super::sum_case::mint_union_member_key(&union, &binding.name).ok()?;
            let resolved_type = if materialize_type {
                Some(Callable {
                    parameters: binding_types(state, &binding.value, |parameter| {
                        Some(parameter.clone())
                    })?,
                    result: union.clone(),
                })
            } else {
                None
            };
            (
                UnionMember {
                    union: union.clone(),
                    member,
                },
                Checked(declaration_occurrence(graph, &union)?),
                resolved_type,
            )
        }
        Target::RecordField(field) => {
            let declared = field.declaration();
            let owner = graph
                .semantic_graph()
                .composite_node(&declared)
                .unwrap_or(&declared);
            let field_identity = AuthoringDeclarationIdentity::RecordField(RecordField::new(
                owner.clone(),
                field.name(),
            ));
            let resolved_type = if materialize_type {
                Some(SemanticType(record_field_type(
                    state,
                    graph,
                    owner,
                    field.name(),
                )?))
            } else {
                None
            };
            (
                field_identity,
                Checked(declaration_occurrence(graph, owner)?),
                resolved_type,
            )
        }
        Target::ModelField(field) => (
            AuthoringDeclarationIdentity::ModelField(field.clone()),
            model_object_owner(state, graph, &field.owner)?,
            None,
        ),
        Target::ModelOperation(object, member) => (
            AuthoringDeclarationIdentity::ModelOperation {
                owner: object.clone(),
                member: member.clone(),
            },
            model_object_owner(state, graph, object)?,
            None,
        ),
        Target::RelationshipEnd(relationship, near) => (
            AuthoringDeclarationIdentity::RelationshipEnd {
                relationship: relationship.clone(),
                near: *near,
            },
            AuthoringDeclarationIdentity::ModelRelationship(relationship.clone()),
            None,
        ),
        Target::TupleConstructor(declared) => {
            let tuple = graph
                .semantic_graph()
                .composite_node(declared)
                .unwrap_or(declared);
            let declaration = Checked(declaration_occurrence(graph, tuple)?);
            let BodyTerm::Aggregate(group) = graph.semantic_graph().node(tuple.clone())?.body()
            else {
                return None;
            };
            if !state.charge(0, group.members.len().saturating_mul(size_of::<NodeKey>())) {
                return None;
            }
            let mut parameters = Vec::with_capacity(group.members.len());
            for member in &group.members {
                if !state.charge(1, 0) {
                    return None;
                }
                let MemberTerm::Leaf(LeafTerm::Reference { target }) = member else {
                    return None;
                };
                parameters.push(target.admitted()?.clone());
            }
            (
                declaration.clone(),
                declaration,
                Some(Callable {
                    parameters,
                    result: tuple.clone(),
                }),
            )
        }
        Target::SourceAlias(index) => {
            let declaration = SourceAlias {
                source: graph.source().clone(),
                index: *index,
            };
            let ty = state.alias_types.get(index).map(|ty| {
                SemanticType(
                    graph
                        .semantic_graph()
                        .composite_node(ty)
                        .unwrap_or(ty)
                        .clone(),
                )
            });
            (declaration.clone(), declaration, ty)
        }
        Target::Declaration(node) => {
            let node = graph.semantic_graph().composite_node(node).unwrap_or(node);
            let declaration = Checked(declaration_occurrence(graph, node)?);
            (
                declaration.clone(),
                declaration,
                Some(SemanticType(node.clone())),
            )
        }
    };
    Some(Resolved {
        declaration,
        owner,
        resolved_type,
    })
}

fn model_object_owner(
    state: &mut State,
    graph: &SourceCheckedGraph,
    object: &EffectiveId,
) -> Option<AuthoringDeclarationIdentity> {
    use super::family::OccurrenceRole;
    for (declaration, id) in graph.checked().object_types() {
        if !state.charge(1, 0) {
            return None;
        }
        if id != object {
            continue;
        }
        if let Some(node) = graph.checked().object_nodes().get(declaration) {
            let origin = graph
                .occurrences
                .first_origin(node, OccurrenceRole::Declaration, |_| true)
                .or_else(|| {
                    graph
                        .occurrences
                        .first_origin(node, OccurrenceRole::Generated, |_| true)
                });
            if let Some(origin) = origin {
                return Some(AuthoringDeclarationIdentity::Checked(OccurrenceKey::new(
                    node.clone(),
                    origin,
                )));
            }
        }
        break;
    }
    Some(AuthoringDeclarationIdentity::ModelObject(object.clone()))
}

fn declaration_occurrence(graph: &SourceCheckedGraph, node: &NodeKey) -> Option<OccurrenceKey> {
    let origin =
        graph
            .occurrences
            .first_origin(node, super::family::OccurrenceRole::Declaration, |_| true)?;
    Some(OccurrenceKey::new(node.clone(), origin))
}

fn record_field_type(
    state: &mut State,
    graph: &SourceCheckedGraph,
    owner: &NodeKey,
    field: &str,
) -> Option<NodeKey> {
    let BodyTerm::Aggregate(group) = graph.semantic_graph().node(owner.clone())?.body() else {
        return None;
    };
    for member in &group.members {
        if !state.charge(1, 0) {
            return None;
        }
        let MemberTerm::Binding(binding) = member else {
            continue;
        };
        if binding.name != field {
            continue;
        }
        let leaf = match &binding.value {
            BindingValue::Leaf(leaf) => leaf,
            BindingValue::Group(group) => match group.members.as_slice() {
                [GroupMember::Binding(binding)] if binding.name == "optional" => &binding.value,
                _ => return None,
            },
            _ => return None,
        };
        let LeafTerm::Reference { target } = leaf else {
            return None;
        };
        return target.admitted().cloned();
    }
    None
}

fn binding_types(
    state: &mut State,
    value: &BindingValue,
    mut semantic_type: impl FnMut(&NodeKey) -> Option<NodeKey>,
) -> Option<Vec<NodeKey>> {
    let BindingValue::Group(group) = value else {
        return None;
    };
    if !state.charge(0, group.members.len().saturating_mul(size_of::<NodeKey>())) {
        return None;
    }
    let mut parameters = Vec::with_capacity(group.members.len());
    for member in &group.members {
        if !state.charge(1, 0) {
            return None;
        }
        let GroupMember::Leaf(LeafTerm::Reference { target }) = member else {
            return None;
        };
        parameters.push(semantic_type(target.admitted()?)?);
    }
    Some(parameters)
}

fn callable(
    state: &mut State,
    graph: &SourceCheckedGraph,
    node: &NodeKey,
) -> Option<ResolvedDeclarationType> {
    let function = graph.semantic_graph().node(node.clone())?;
    let BodyTerm::Aggregate(group) = function.body() else {
        return None;
    };
    let MemberTerm::Binding(parameters) = group.members.first()? else {
        return None;
    };
    let parameters = binding_types(state, &parameters.value, |parameter| {
        graph
            .semantic_graph()
            .node(parameter.clone())?
            .semantic_type()
    })?;
    Some(ResolvedDeclarationType::Callable {
        parameters,
        result: function.semantic_type()?,
    })
}

impl State {
    fn scoped_profile(&mut self, effective: &str, provider: &str) -> Option<PositionProfile> {
        self.charge(
            1,
            size_of::<PositionProfile>()
                .saturating_add(effective.len())
                .saturating_add(provider.len()),
        )
        .then(|| PositionProfile::Scoped {
            effective: effective.to_owned(),
            provider: provider.to_owned(),
        })
    }

    pub(crate) fn independent_profile(&mut self) {
        if self.profile.is_none() && self.ambiguous.is_empty() {
            self.profile = Some(PositionProfile::Independent);
        }
    }

    pub(crate) fn admits(&self, form: crate::value::layer::LayerForm) -> bool {
        self.governing_layer.is_some_and(|layer| layer.admits(form))
    }

    #[implements("FR-255-AC-72")]
    fn stopped(&mut self) -> bool {
        let before = self.cancel.charges();
        let cancelled = self.cancel.poll();
        self.counted_polls = self
            .counted_polls
            .saturating_add(u64::from(self.cancel.charges().saturating_sub(before)));
        cancelled || self.limit.is_some()
    }

    pub(crate) fn remaining_work(&self) -> u64 {
        self.budget
            .work_limit()
            .saturating_sub(self.budget.work_units())
    }

    pub(crate) fn observe_native<T>(&mut self, run: impl FnOnce(&Cancel) -> T) -> T {
        let before = self.cancel.charges();
        let result = run(&self.cancel);
        self.counted_polls = self
            .counted_polls
            .saturating_add(u64::from(self.cancel.charges().saturating_sub(before)));
        result
    }

    pub(crate) fn copy_type(&mut self, value_type: &ValueType) -> Option<ValueType> {
        value_type
            .try_clone_with_funding(&mut |request| self.fund_value(request))
            .ok()
    }

    pub(crate) fn copy_object(&mut self, object: &EffectiveId) -> Option<EffectiveId> {
        object
            .try_clone_with_funding(&mut |request| self.fund_value(request))
            .ok()
    }

    fn fund_value(&mut self, request: filament_exact::ValueFundingRequest) -> Result<(), ()> {
        if self.stopped() {
            return Err(());
        }
        self.budget.admit_value_funding(request).map_err(|limit| {
            self.limit = Some(limit);
        })
    }

    pub(crate) fn charge(&mut self, work: u64, storage: usize) -> bool {
        if self.stopped() {
            return false;
        }
        if let Err(limit) = self
            .budget
            .admit_work(work)
            .and_then(|()| self.budget.admit_output_materialization(storage))
        {
            self.limit = Some(limit);
            return false;
        }
        true
    }
}

fn includes_layer(
    layer: crate::value::layer::HeaderLayer,
    required: crate::value::layer::HeaderLayer,
) -> bool {
    layer == required
        || layer
            .requires()
            .iter()
            .any(|layer| includes_layer(*layer, required))
}

pub(crate) fn binding_site(location: &ExpressionLocation, slot: usize) -> BinderSite {
    BinderSite {
        binder: location.clone(),
        slot,
    }
}
