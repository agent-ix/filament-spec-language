// SPDX-License-Identifier: AGPL-3.0-or-later
//! Declaration identity and query-local observations of a source check.

use std::collections::{BTreeMap, BTreeSet};
use std::mem::size_of;
use std::sync::{Arc, Mutex};

use filament_checked::key::DeclarationKey;
use filament_checked::node::{EndSide, RecordField};
use filament_exact::{
    Cancel, EffectiveId, Needed, NodeKey, PhysicalStop, Stop, StorageBox, StorageLease, ValueType,
};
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
    /// A binder admitted by a checked hyper claim, with no separate declaration occurrence.
    HyperBinding {
        /// The settled occurrence of the claim.
        owner: OccurrenceKey,
        /// The native declaration slot within that claim.
        binding: HyperBindingSlot,
    },
}

/// An authored slot in a checked hyper claim.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum HyperBindingSlot {
    /// A trace quantifier in declaration order.
    Trace(usize),
    /// An object parameter in declaration order.
    Parameter(usize),
    /// A relation execution in declaration order.
    Execution(usize),
}

/// The established semantic type or callable signature of an admitted name.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ResolvedDeclarationType {
    /// The checked type node of a value, or the checked domain of a trace role.
    SemanticType(NodeKey),
    /// The checker’s resolved value type where the graph has no corresponding type node.
    AdmittedValue(StorageBox<ValueType>),
    /// A callable signature that retains the checker’s types directly.
    AdmittedCallable {
        /// Resolved parameter types in declaration order.
        parameters: Vec<StorageBox<ValueType>>,
        /// The operation’s resolved result type.
        result: StorageBox<ValueType>,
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

/// A checked authoring query stopped before settling a complete answer.
#[derive(Clone, Debug, thiserror::Error)]
pub enum AuthoringQueryFailure {
    /// The request's projected-node ceiling was reached.
    #[error("{0}")]
    ProjectedNodes(OutputAdmissionFailure),
    /// Cancellation, value limits or live storage stopped the query.
    #[error("the checked authoring query stopped: {0:?}")]
    Stopped(Stop),
}

#[derive(Debug)]
pub(crate) struct State {
    cancel: Cancel,
    budget: OutputAdmission,
    values: super::stage_exec::StageExec,
    failure: Option<AuthoringQueryFailure>,
    retained: Option<StorageLease>,
    pub(crate) uses: Vec<(Span, Target)>,
    pub(crate) definitions: BTreeMap<Target, Span>,
    pub(crate) scope: Option<ScopeObservation>,
    pub(crate) type_site: Option<Span>,
    pub(crate) governing_layer: Option<crate::value::layer::HeaderLayer>,
    pub(crate) profile: Option<PositionProfile>,
    pub(crate) ambiguous: Vec<PositionProfile>,
    pub(crate) binders: BTreeMap<BinderSite, OccurrenceKey>,
    pub(crate) binder_aliases: BTreeMap<BinderSite, BinderSite>,
    pub(crate) readable_parameters: BTreeMap<ExpressionLocation, BTreeSet<usize>>,
    pub(crate) owner_sites: BTreeMap<
        filament_semantic_value::location::ExpressionOwner,
        (
            super::node_key::NodeRef,
            ExpressionLocation,
            super::family::OccurrenceRole,
        ),
    >,
    pub(crate) owner_records: BTreeMap<filament_semantic_value::location::ExpressionOwner, usize>,
    pub(crate) owners: BTreeMap<filament_semantic_value::location::ExpressionOwner, OccurrenceKey>,
    hyper_bindings: BTreeMap<ExpressionLocation, HyperBindings>,
    pub(crate) hyper_domains: BTreeMap<(ExpressionLocation, HyperBindingSlot), NodeKey>,
    pub(crate) hyper_token_spans: BTreeMap<(usize, usize), Span>,
    operation_parameters: BTreeMap<(EffectiveId, String, usize), Span>,
    pub(crate) formal_tokens: BTreeMap<(usize, usize), Span>,
    pub(crate) record_field_tokens: BTreeMap<(usize, usize), Span>,
    pub(crate) dispatch_tokens: BTreeMap<(usize, usize), Span>,
    pub(crate) supplemental_dispatch: Vec<filament_checked::model::dispatch::DispatchOperation>,
    pub(crate) incomplete_dispatch: bool,
    pub(crate) foreign_definitions: BTreeMap<(RawSourceRef, NodeKey), (RawSourceRef, Span)>,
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
    ModelObject(EffectiveId),
    ModelField(FieldRef),
    ModelOperation(EffectiveId, String),
    RelationshipEnd(DeclarationKey, EndSide),
    TupleConstructor(NodeKey),
    Declaration(NodeKey),
    HyperBinding(ExpressionLocation, HyperBindingSlot),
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

type HyperBindings = BTreeMap<HyperNamespace, BTreeMap<String, HyperRole>>;

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum HyperNamespace {
    Trace,
    Parameter,
    Execution,
}

impl HyperBindingSlot {
    fn namespace(self) -> HyperNamespace {
        match self {
            Self::Trace(_) => HyperNamespace::Trace,
            Self::Parameter(_) => HyperNamespace::Parameter,
            Self::Execution(_) => HyperNamespace::Execution,
        }
    }
}

#[derive(Debug)]
struct HyperRole {
    binding: HyperBindingSlot,
    value_type: Option<ValueType>,
    model: Option<String>,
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
                values: super::stage_exec::StageExec::observing(cancel.clone()),
                cancel,
                budget: OutputAdmission::new(limits),
                failure: None,
                retained: None,
                uses: Vec::new(),
                definitions: BTreeMap::new(),
                scope: None,
                type_site: None,
                governing_layer: None,
                profile: None,
                ambiguous: Vec::new(),
                binders: BTreeMap::new(),
                binder_aliases: BTreeMap::new(),
                readable_parameters: BTreeMap::new(),
                owner_sites: BTreeMap::new(),
                owner_records: BTreeMap::new(),
                owners: BTreeMap::new(),
                formal_tokens: BTreeMap::new(),
                record_field_tokens: BTreeMap::new(),
                dispatch_tokens: BTreeMap::new(),
                supplemental_dispatch: Vec::new(),
                incomplete_dispatch: false,
                foreign_definitions: BTreeMap::new(),
                hyper_bindings: BTreeMap::new(),
                hyper_domains: BTreeMap::new(),
                hyper_token_spans: BTreeMap::new(),
                operation_parameters: BTreeMap::new(),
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
    ) -> Result<(Option<PositionProfile>, AuthoringQueryOutput), AuthoringQueryFailure> {
        let mut state = self.0.state.lock().expect("authoring state lock");
        state.stopped();
        if let Some(failure) = &state.failure {
            return Err(failure.clone());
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

    /// Admit existing source-location traversal for the query before doing it.
    pub fn admit_source_work(&self) -> bool {
        self.with_state(|state| state.charge(1, 0)).unwrap_or(false)
    }

    /// Reserve the facade's final source projection in the original output owner.
    pub fn admit_projection(
        &self,
        projected_nodes: u64,
        bytes: usize,
    ) -> Result<(), AuthoringQueryFailure> {
        let mut state = self.0.state.lock().expect("authoring state lock");
        state.charge(projected_nodes, bytes);
        state.failure.clone().map_or(Ok(()), Err)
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

    /// Keep a settled library declaration's token from its actual declaring unit.
    pub fn imported_function_definition(
        &self,
        graph: &SourceCheckedGraph,
        source: &RawSourceRef,
        index: usize,
        token: Span,
    ) {
        let Some(node) = graph.function_identity_at(index) else {
            return;
        };
        self.with_state(|state| {
            if state.charge(
                1,
                size_of::<((RawSourceRef, NodeKey), (RawSourceRef, Span))>()
                    .saturating_add(source_label_bytes(graph.source()))
                    .saturating_add(source_label_bytes(source)),
            ) {
                state
                    .foreign_definitions
                    .insert((graph.source().clone(), node), (source.clone(), token));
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

    pub(crate) fn protocol_scope(
        &self,
        body: &ExpressionLocation,
        span: Span,
        profile: &str,
        bindings: impl Iterator<Item = (usize, BinderSite)>,
    ) {
        self.direct_context(span, profile, profile);
        self.with_state(|state| {
            let mut readable = BTreeSet::new();
            for (slot, declaration) in bindings {
                if !state.charge(
                    1,
                    size_of::<(BinderSite, BinderSite)>() + size_of::<usize>(),
                ) {
                    return;
                }
                readable.insert(slot);
                state
                    .binder_aliases
                    .insert(binding_site(body, slot), declaration);
            }
            if state.charge(0, size_of::<(ExpressionLocation, BTreeSet<usize>)>()) {
                state.readable_parameters.insert(body.clone(), readable);
            }
        });
    }

    pub(crate) fn direct_context(&self, span: Span, effective: &str, provider: &str) {
        if self.contains(span) {
            self.with_state(|state| {
                state.governing_layer = crate::value::layer::HeaderLayer::from_identity(effective);
                state.profile = state.scoped_profile(effective, provider);
            });
        }
    }

    pub(crate) fn readable_scope(
        &self,
        body: &ExpressionLocation,
        slots: impl Iterator<Item = usize>,
    ) {
        self.with_state(|state| {
            if !state.charge(1, size_of::<(ExpressionLocation, BTreeSet<usize>)>()) {
                return;
            }
            let mut readable = BTreeSet::new();
            for slot in slots {
                if !state.charge(1, size_of::<usize>()) {
                    return;
                }
                readable.insert(slot);
            }
            state.readable_parameters.insert(body.clone(), readable);
        });
    }

    #[implements("FSpec-FR-303-AC-4", "FSpec-FR-303-AC-5")]
    pub(crate) fn hyper_binding(
        &self,
        body: &ExpressionLocation,
        token: &fsl_forms::DeclaredName,
        binding: HyperBindingSlot,
        value_type: Option<&ValueType>,
        model: Option<&str>,
    ) {
        self.with_state(|state| {
            let namespace = binding.namespace();
            if !state.charge(
                1,
                size_of::<(ExpressionLocation, String, HyperRole)>()
                    .saturating_add(token.name.len())
                    .saturating_add(model.map_or(0, str::len)),
            ) {
                return;
            }
            let new_namespace = state
                .hyper_bindings
                .get(body)
                .is_none_or(|bindings| !bindings.contains_key(&namespace));
            if new_namespace
                && !state.charge(
                    0,
                    size_of::<(HyperNamespace, BTreeMap<String, HyperRole>)>(),
                )
            {
                return;
            }
            let value_type = match value_type {
                Some(value_type) => {
                    let Some(value_type) = state.copy_type(value_type) else {
                        return;
                    };
                    Some(value_type)
                }
                None => None,
            };
            state
                .hyper_bindings
                .entry(body.clone())
                .or_default()
                .entry(namespace)
                .or_default()
                .insert(
                    token.name.clone(),
                    HyperRole {
                        binding,
                        value_type,
                        model: model.map(str::to_owned),
                    },
                );
            if self.kind() == AuthoringQueryKind::Navigation
                && state.charge(0, size_of::<(Target, Span)>())
            {
                state
                    .definitions
                    .insert(Target::HyperBinding(body.clone(), binding), token.span);
            }
        });
    }

    /// Keep the trace token of an actual indexed or step-label expression.
    pub fn hyper_trace_token(&self, expression: Span, trace: Span) {
        self.with_state(|state| {
            if state.charge(1, size_of::<((usize, usize), Span)>()) {
                state
                    .hyper_token_spans
                    .insert((expression.start, expression.end), trace);
            }
        });
    }

    pub(crate) fn hyper_trace_use(
        &self,
        owner: &ExpressionLocation,
        trace: &str,
        expression: Span,
        model: Option<&str>,
    ) {
        let Some(span) = self
            .with_state(|state| {
                if !state.charge(1, 0) {
                    return None;
                }
                state
                    .hyper_token_spans
                    .get(&(expression.start, expression.end))
                    .copied()
            })
            .flatten()
        else {
            return;
        };
        self.hyper_role_use(owner, HyperNamespace::Trace, trace, span, model);
    }

    #[implements("FSpec-FR-303-AC-4", "FSpec-FR-303-AC-5")]
    pub(super) fn hyper_role_use(
        &self,
        owner: &ExpressionLocation,
        namespace: HyperNamespace,
        selected: &str,
        span: Span,
        model: Option<&str>,
    ) {
        if self.kind() == AuthoringQueryKind::Completion && !self.contains(span) {
            return;
        }
        self.with_state(|state| {
            if !state.charge(1, 0) {
                return;
            }
            let Some(namespaces) = state.hyper_bindings.remove(owner) else {
                return;
            };
            let Some((bindings, role)) = namespaces
                .get(&namespace)
                .and_then(|bindings| bindings.get(selected).map(|role| (bindings, role)))
            else {
                state.hyper_bindings.insert(owner.clone(), namespaces);
                return;
            };
            let model = if namespace == HyperNamespace::Parameter {
                role.model.as_deref()
            } else {
                model
            };
            if self.kind() == AuthoringQueryKind::Navigation {
                if state.charge(1, size_of::<(Span, Target)>()) {
                    state
                        .uses
                        .push((span, Target::HyperBinding(owner.clone(), role.binding)));
                }
            } else if state.profile.is_some() && state.charge(1, size_of::<ScopeObservation>()) {
                let mut candidates = Vec::new();
                for (spelling, candidate) in bindings {
                    if !state.charge(1, 0) {
                        break;
                    }
                    if model.is_some_and(|model| candidate.model.as_deref() != Some(model)) {
                        continue;
                    }
                    let admitted_type = match &candidate.value_type {
                        Some(value_type) => {
                            let Some(value_type) = state.retained_copy(value_type) else {
                                break;
                            };
                            Some(ResolvedDeclarationType::AdmittedValue(value_type))
                        }
                        None => None,
                    };
                    if !state.charge(
                        1,
                        size_of::<CandidateObservation>().saturating_add(spelling.len()),
                    ) {
                        break;
                    }
                    candidates.push(CandidateObservation {
                        spelling: spelling.clone(),
                        target: Target::HyperBinding(owner.clone(), candidate.binding),
                        admitted_type,
                    });
                }
                state.scope = Some(ScopeObservation {
                    region: span,
                    replacement: span,
                    candidates,
                });
            }
            state.hyper_bindings.insert(owner.clone(), namespaces);
        });
    }

    pub(crate) fn hyper_parameter_use(
        &self,
        owner: &ExpressionLocation,
        parameter: &str,
        span: Span,
    ) {
        self.hyper_role_use(owner, HyperNamespace::Parameter, parameter, span, None);
    }

    pub(crate) fn hyper_record_type(
        &self,
        owner: &ExpressionLocation,
        name: &str,
    ) -> Option<NodeKey> {
        self.with_state(|state| {
            if !state.charge(1, 0) {
                return None;
            }
            match state
                .hyper_bindings
                .get(owner)?
                .get(&HyperNamespace::Trace)?
                .get(name)?
                .value_type
                .as_ref()?
            {
                ValueType::Composite(record) => Some(record.clone()),
                _ => None,
            }
        })
        .flatten()
    }

    pub(crate) fn reference_type(
        &self,
        name: &fsl_forms::NameForm,
        object: Option<&EffectiveId>,
        spellings: &super::model_spelling::ModelSpellings,
        unit: Option<&RawSourceRef>,
    ) {
        if self.kind() == AuthoringQueryKind::Navigation {
            if let Some(object) = object {
                self.independent_context(name.span);
                self.with_state(|state| {
                    if !state.charge(1, size_of::<(Span, Target)>()) {
                        return;
                    }
                    if let Some(object) = state.copy_object(object) {
                        state.uses.push((name.span, Target::ModelObject(object)));
                    }
                });
            } else {
                self.unbound(name.span);
            }
            return;
        }
        if !self.contains(name.span) {
            return;
        }
        self.with_state(|state| {
            if !state.charge(1, size_of::<ScopeObservation>()) {
                return;
            }
            let (alias, entries) = spellings.object_namespace(unit, &name.name);
            let qualifier_bytes = if alias == super::source_model::ALIAS {
                0
            } else {
                alias.len() + 2
            };
            let mut candidates = Vec::new();
            for (member, object) in entries {
                if !state.charge(1, 0) {
                    return;
                }
                let Some(object) = object else { continue };
                if !state.charge(
                    0,
                    size_of::<CandidateObservation>()
                        .saturating_add(qualifier_bytes)
                        .saturating_add(member.len()),
                ) {
                    return;
                }
                let Some(object) = state.copy_object(object) else {
                    return;
                };
                candidates.push(CandidateObservation {
                    spelling: super::source_model::qualified(alias, member),
                    target: Target::ModelObject(object),
                    admitted_type: None,
                });
            }
            state.type_site = None;
            state.scope = Some(ScopeObservation {
                region: name.span,
                replacement: name.span,
                candidates,
            });
            state.independent_profile();
        });
    }

    pub(crate) fn operation_parameter(
        &self,
        owner: &EffectiveId,
        member: &str,
        index: usize,
        span: Span,
    ) {
        if self.kind() == AuthoringQueryKind::Navigation {
            self.with_state(|state| {
                if state.charge(
                    1,
                    size_of::<((EffectiveId, String, usize), Span)>().saturating_add(member.len()),
                ) {
                    state
                        .operation_parameters
                        .insert((owner.clone(), member.to_owned(), index), span);
                }
            });
        }
    }

    pub(crate) fn relation_parameter(
        &self,
        site: BinderSite,
        owner: &EffectiveId,
        member: &str,
        index: usize,
    ) {
        if self.kind() == AuthoringQueryKind::Navigation {
            self.with_state(|state| {
                if state.charge(1, size_of::<(Target, Span)>().saturating_add(member.len())) {
                    if let Some(span) = state
                        .operation_parameters
                        .get(&(owner.clone(), member.to_owned(), index))
                        .copied()
                    {
                        state.definitions.insert(Target::Binder(site), span);
                    }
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
            if HeaderLayer::from_identity(selected)
                .is_some_and(|layer| includes_layer(layer, HeaderLayer::ModelComplete))
            {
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
                _ => scalar.and_then(|scalar| {
                    super::builtin_scalar_type_key(
                        package,
                        scalar,
                        state.values.bounds(),
                        state.values.storage(),
                    )
                    .ok()
                }),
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
            if !state.ambiguous.is_empty() || state.failure.is_some() {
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
                        | Target::ModelObject(_)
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
        let target = state.canonical_target(&target).into_owned();
        let resolved = resolve_target(state, graph, &target, false)?;
        let definition = match &target {
            Target::Imported(owner, node) => {
                if !state.charge(1, source_label_bytes(owner)) {
                    return None;
                }
                let key = (owner.clone(), node.clone());
                let (owner, span) = state.foreign_definitions.get(&key)?;
                let reserved = size_of::<SourceRegion>().saturating_add(source_label_bytes(owner));
                let span = *span;
                if !state.charge(1, reserved) {
                    return None;
                }
                source_region(&state.foreign_definitions.get(&key)?.0, span)?
            }
            _ => {
                if !state.charge(
                    1,
                    size_of::<SourceRegion>().saturating_add(source_label_bytes(source)),
                ) {
                    return None;
                }
                source_region(source, *state.definitions.get(&target)?)?
            }
        };
        let mut references = Vec::new();
        let mut reference_count = 0usize;
        for index in 0..state.uses.len() {
            if !state.charge(1, 0) {
                return None;
            }
            if state.same_binding(&state.uses[index].1, &target) {
                reference_count = reference_count.saturating_add(1);
            }
        }
        if !state.charge(0, reference_count.saturating_mul(size_of::<SourceRegion>()))
            || references.try_reserve_exact(reference_count).is_err()
        {
            return None;
        }
        for index in 0..state.uses.len() {
            if !state.charge(1, 0) {
                return None;
            }
            let (span, found) = &state.uses[index];
            if state.same_binding(found, &target) {
                let span = *span;
                if !state.charge(1, source_label_bytes(source)) {
                    return None;
                }
                references.push(source_region(source, span)?);
            }
        }
        if state.stopped() {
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
        let count = scope.candidates.len();
        if !state.charge(0, count.saturating_mul(size_of::<CheckedCompletion>()))
            || candidates.try_reserve_exact(count).is_err()
        {
            return None;
        }
        for CandidateObservation {
            spelling,
            target,
            admitted_type,
        } in scope.candidates
        {
            if !state.charge(1, 0) {
                return None;
            }
            let target = state.canonical_target(&target).into_owned();
            let resolved = resolve_target(state, graph, &target, admitted_type.is_none())?;
            candidates.push(CheckedCompletion {
                spelling,
                declaration: resolved.declaration,
                owner: resolved.owner,
                resolved_type: admitted_type.or(resolved.resolved_type)?,
            });
        }
        if state.stopped() {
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

fn source_region(source: &RawSourceRef, span: Span) -> Option<SourceRegion> {
    SourceRegion::new(
        source.clone(),
        u64::try_from(span.start).ok()?,
        u64::try_from(span.end).ok()?,
    )
    .ok()
}

fn source_label_bytes(source: &RawSourceRef) -> usize {
    source
        .authority()
        .len()
        .saturating_add(source.identity().len())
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
            if let Some(owner) = state.owners.get(&site.binder.origin) {
                let ty = graph
                    .semantic_graph()
                    .node(key.node().clone())?
                    .semantic_type()?;
                return Some(Resolved {
                    declaration: Checked(key.clone()),
                    owner: Checked(owner.clone()),
                    resolved_type: Some(SemanticType(ty)),
                });
            }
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
            let member = super::sum_case::mint_union_member_key(
                &union,
                &binding.name,
                state.values.bounds(),
                state.values.storage(),
            )
            .ok()?;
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
        Target::ModelObject(object) => {
            let owner = model_object_owner(state, graph, object)?;
            let resolved_type = if materialize_type {
                let object = state.copy_object(object)?;
                Some(ResolvedDeclarationType::AdmittedValue(
                    state.retained_type(ValueType::Reference(object))?,
                ))
            } else {
                None
            };
            (owner.clone(), owner, resolved_type)
        }
        Target::HyperBinding(body, binding) => {
            let owner = state.owners.get(&body.origin)?.clone();
            let resolved_type = materialize_type
                .then(|| {
                    state
                        .hyper_domains
                        .get(&(body.clone(), *binding))
                        .cloned()
                        .map(SemanticType)
                })
                .flatten();
            (
                AuthoringDeclarationIdentity::HyperBinding {
                    owner: owner.clone(),
                    binding: *binding,
                },
                Checked(owner),
                resolved_type,
            )
        }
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
    pub(crate) fn copy_source_label(&mut self, source: &RawSourceRef) -> Option<RawSourceRef> {
        self.charge(1, source_label_bytes(source))
            .then(|| source.clone())
    }

    fn same_binding(&self, observed: &Target, selected: &Target) -> bool {
        if let (Target::Binder(observed), Target::Binder(selected)) = (observed, selected) {
            self.binder_aliases.get(observed).unwrap_or(observed) == selected
        } else {
            observed == selected
        }
    }

    fn canonical_target<'a>(&'a self, target: &'a Target) -> std::borrow::Cow<'a, Target> {
        if let Target::Binder(site) = target {
            if let Some(canonical) = self.binder_aliases.get(site) {
                return std::borrow::Cow::Owned(Target::Binder(canonical.clone()));
            }
        }
        std::borrow::Cow::Borrowed(target)
    }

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
        if self.failure.is_none() {
            if let Err(stop) = self.values.bounds().poll() {
                self.failure = Some(AuthoringQueryFailure::Stopped(stop));
            }
        }
        self.failure.is_some()
    }

    /// Run a native step under the query's cancellation and the bounded
    /// exact arithmetic its values are admitted under.
    pub(crate) fn observe_native<T>(
        &mut self,
        run: impl FnOnce(&Cancel, super::exact_ops::Exact<'_>) -> T,
    ) -> T {
        run(
            &self.cancel,
            super::exact_ops::Exact::new(self.values.bounds(), self.values.storage()),
        )
    }

    pub(crate) fn copy_type(&mut self, value_type: &ValueType) -> Option<ValueType> {
        if self.stopped() {
            return None;
        }
        let copied = value_type.checked_copy(self.values.bounds(), self.values.storage());
        self.keep_stop(copied)
    }

    /// `value_type` retained shared under the query's bounds.
    pub(crate) fn retained_type(&mut self, value_type: ValueType) -> Option<StorageBox<ValueType>> {
        if self.stopped() {
            return None;
        }
        let retained =
            StorageBox::admitted(value_type, self.values.bounds(), self.values.storage());
        self.keep_stop(retained)
    }

    /// A copy of `value_type` retained shared under the query's bounds.
    pub(crate) fn retained_copy(
        &mut self,
        value_type: &ValueType,
    ) -> Option<StorageBox<ValueType>> {
        let copy = self.copy_type(value_type)?;
        self.retained_type(copy)
    }

    pub(crate) fn option_type(&mut self, payload: ValueType) -> Option<ValueType> {
        if self.stopped() {
            return None;
        }
        let option = ValueType::option(payload, self.values.bounds(), self.values.storage());
        self.keep_stop(option)
    }

    pub(crate) fn copy_object(&mut self, object: &EffectiveId) -> Option<EffectiveId> {
        if self.stopped() {
            return None;
        }
        Some(object.clone())
    }

    pub(crate) fn keep_stop<T>(&mut self, result: Result<T, Stop>) -> Option<T> {
        match result {
            Ok(value) => Some(value),
            Err(stop) => {
                self.failure = Some(AuthoringQueryFailure::Stopped(stop));
                None
            }
        }
    }

    pub(crate) fn charge(&mut self, projected_nodes: u64, storage: usize) -> bool {
        if self.stopped() {
            return false;
        }
        if let Err(limit) = self.budget.admit_projected_nodes(projected_nodes) {
            self.failure = Some(AuthoringQueryFailure::ProjectedNodes(limit));
            return false;
        }
        let reserved = self.reserve_retained(storage);
        self.keep_stop(reserved).is_some()
    }

    fn reserve_retained(&mut self, bytes: usize) -> Result<(), Stop> {
        if bytes == 0 {
            return Ok(());
        }
        let capacity = || {
            Stop::Physical(PhysicalStop::Capacity {
                requested: Needed::Unrepresentable,
            })
        };
        let bytes = u64::try_from(bytes).map_err(|_| capacity())?;
        match &mut self.retained {
            Some(lease) => lease.resize(lease.bytes().checked_add(bytes).ok_or_else(capacity)?),
            None => {
                self.retained = Some(self.values.storage().reserve(bytes)?);
                Ok(())
            }
        }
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
