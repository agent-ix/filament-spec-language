// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-104: the `ProtocolClause` family's S3 check of a state clause
//! (ADR-012 §2, §15.7), and its `requirements` hook.
//!
//! The FR-091 assembler resolves a [`StateClauseForm`]'s profile alias, its
//! context type `M::T` and, for a `pre` or `post` clause, its operation in
//! `M::T`'s effective view (FR-103), and refuses an unresolved name at its
//! span, into a [`StateClauseDeclaration`]. [`ProtocolClauseFamily::check`]
//! then types the body as a Boolean under its clause kind, with `self`,
//! `result` and the operation's parameters bound, gives every model read
//! its observation ([`Observations`]) and runs the static definedness check
//! over observation-keyed facts. [`PackageDeclarations::check`] lowers each
//! checked clause after every function (a clause body may call one), which
//! mints its node identity and records its `claim` occurrence, and keys one
//! `operation-contract` record per clause and one per frame of an operation
//! a `pre` or `post` clause names.
//!
//! [`StateClauseForm`]: fsl_forms::StateClauseForm
//! [`PackageDeclarations::check`]: super::PackageDeclarations::check

use crate::check::node_walk::NodeWalk;
use crate::check::Edge;
use filament_checked::node::{AuthoredBound, NodeKind};
use filament_semantic_value::node_table::{standalone, DebugTable, DebugWith, NodeKeyDebug};
use std::collections::{BTreeMap, BTreeSet};

use filament_exact::{EffectiveId, Identifier, NodeKey, Origin, ValueType};
use filament_semantic_value::bound::DomainKey;
use filament_semantic_value::temporal::StateClauseKind;
use fsl_forms::{ClauseKind, DeclarationSpans, Expression};
use fsl_foundation::diagnostic::{StageFailure, Staged};
use fsl_foundation::selection::AuthoredProfileSelection;

use super::check::{bind_parameters, Signatures, StateContext, Typer};
use super::claims::{wire, RequirementRecord};
use super::facts::{CheckedFacts, Definedness};
use super::lowering::{AdmittedModel, LoweredClause};
use super::observation::Observations;
use super::references::{body_objects, ModelReferences};
use super::refusal::{CheckCause, KeyFault, SemanticCheckRefusal};
use super::Scope;
use crate::family::{
    classify_domains, classify_extent, CheckContext, CheckOutcome, ClaimExtent, ClassifyFailure,
    FamilyContract, Requirements,
};
use crate::model::clause_observation::Observation;
use crate::model::domain_package::DomainPackageRecord;
use crate::model::operation::OperationDeclaration;
use filament_checked::key::DeclarationKey;
use filament_checked::model::capability::Capability;
use filament_checked::model::dispatch::DispatchTable;
use filament_checked::CheckedBody;
use filament_checked::CheckedNode;
use filament_semantic_value::checking::CheckingLimits;
use filament_semantic_value::declaration::TypeEnvironment;
use filament_semantic_value::location::ExpressionLocation as Location;
use fsl_foundation::bound::DomainKind;
use ix_trace_rs::implements;

/// The observation a clause of `kind` reads (FR-104, FR-107): `current`
/// for an invariant or constraint, `pre` for a precondition, `post` for a
/// postcondition.
/// The checker types the clause's reads by it and S6a selects the clause's
/// own observation by it.
pub(crate) fn observation_of(kind: StateClauseKind) -> Observation {
    match kind {
        StateClauseKind::Invariant | StateClauseKind::Constraint => Observation::Current,
        StateClauseKind::Precondition => Observation::Pre,
        StateClauseKind::Postcondition => Observation::Post,
    }
}

/// The operation a `pre` or `post` clause names, resolved in its context
/// type's effective view (FR-103).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClauseOperation {
    /// The object type that declares the operation: the context type, or
    /// the ancestor the context type inherits it from.
    pub declaring: EffectiveId,
    /// The operation.
    pub declaration: OperationDeclaration,
}

/// FR-115 (ADR-017 PF-3): a `Frame` selection's operation, resolved once
/// against a checked package by
/// [`FslCheckedGraph::resolve_operation`](super::FslCheckedGraph::resolve_operation):
/// the object type's declaration key, which carries its domain package, and
/// the operation's identifier, looked up under that key. Its fields are
/// private, so no other path builds one:
/// ```compile_fail,E0451
/// # use fsl_semantics::check::OperationSelection;
/// let forged = OperationSelection {
///     object: todo!(),
///     operation: todo!(),
/// };
/// ```
/// Its public name remains usable outside the checker:
/// ```no_run
/// use fsl_semantics::check::OperationSelection;
/// fn holds(selection: OperationSelection) -> OperationSelection { selection }
/// ```
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OperationSelection {
    pub(super) object: DeclarationKey,
    pub(super) operation: Identifier,
}

impl OperationSelection {
    /// The object type's declaration key.
    pub fn object(&self) -> &DeclarationKey {
        &self.object
    }

    /// The operation's identifier.
    pub fn operation(&self) -> &Identifier {
        &self.operation
    }
}

/// FR-115: one operation that a state clause or a protocol attempt of the
/// unit names, with the identities of its FR-105 `state`/`operation_anchor`
/// and `state`/`frame` nodes and the frame's own `generated` occurrence
/// (FR-104). There is one per (declaring object type, operation name),
/// however many clauses and attempts name the operation; an operation that
/// none names has none, since the package holds no frame node for it
/// (FR-105).
#[derive(Clone, Eq, PartialEq)]
pub struct CheckedOperationFrame {
    pub(crate) operation: ClauseOperation,
    pub(crate) anchor: NodeKey,
    pub(crate) frame: NodeKey,
    pub(crate) frame_origin: Origin,
}

impl DebugWith for CheckedOperationFrame {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        let Self {
            operation,
            anchor,
            frame,
            frame_origin,
        } = self;
        f.debug_struct("CheckedOperationFrame")
            .field("operation", &operation)
            .field("anchor", &NodeKeyDebug(anchor, table))
            .field("frame", &NodeKeyDebug(frame, table))
            .field("frame_origin", &frame_origin)
            .finish()
    }
}

impl std::fmt::Debug for CheckedOperationFrame {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

impl CheckedOperationFrame {
    /// The operation, resolved as FR-104 resolves a clause's operation.
    pub fn operation(&self) -> &ClauseOperation {
        &self.operation
    }

    /// The operation's `state`/`operation_anchor` node identity.
    pub fn anchor(&self) -> NodeKey {
        self.anchor.clone()
    }

    /// The operation's `state`/`frame` node identity.
    pub fn frame(&self) -> NodeKey {
        self.frame.clone()
    }

    /// The `Origin` of the frame node's own `generated` occurrence
    /// (FR-104-AC-5): with the frame node's wire identity, the occurrence
    /// key the frame's `operation-contract` requirement is recorded under
    /// and a frame counterexample names (FR-116).
    pub fn frame_origin(&self) -> &Origin {
        &self.frame_origin
    }
}

/// One protocol `attempt` the FR-091 assembler admitted (FR-114
/// "Behavior"): its operation resolved exactly as a `pre`/`post` clause's own
/// (FR-104), by the same assembler pass that resolves
/// [`StateClauseDeclaration`]s, so an attempt's operation and a clause's
/// operation naming the same `M::T::op` always agree on identity. The
/// `contracts` list stays on the attempt's own S2 form
/// (`fsl_forms::AttemptForm::contracts`, unresolved): checking it needs the
/// unit's other state clauses, which are checked at S3, not the assembler
/// (`check::protocol_clause` binds it).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AttemptDeclaration {
    /// The index into the owning `ProtocolDeclarationForm::declarations` of
    /// this attempt's own static declaration (`ProtocolNodeKind::Attempt`),
    /// the same index [`fsl_forms::AttemptForm::declaration`] carries.
    pub declaration: usize,
    /// The resolved operation `on M::T::op` names.
    pub operation: ClauseOperation,
    /// The object type the attempt's `on M::T::op` names: the type of its
    /// receiver.
    pub receiver: filament_exact::EffectiveId,
    /// The population domain of the type declaring the operation, resolved
    /// the same way a state clause's own `frame_population` is
    /// (FR-104 "Requirements"): `None` when the declaring type shares no
    /// population.
    pub frame_population: Option<PopulationDomain>,
}

/// One invariant, constraint, precondition or postcondition the FR-091
/// assembler admitted (FR-104 "Inputs"): every
/// name of its header resolved, its body as S2 built it.
#[derive(Clone, Debug)]
pub struct StateClauseDeclaration {
    /// Invariant, constraint, precondition or postcondition.
    pub kind: StateClauseKind,
    /// The declared clause name.
    pub name: String,
    /// The source declaring this clause, for FR-480 source-local imports.
    pub source_owner: Option<fsl_foundation::source::provenance::RawSourceRef>,
    /// The span of the authored clause name, used for binding refusals.
    pub name_span: fsl_foundation::Span,
    /// The operation name exactly as authored in `on M::T::op`; it is
    /// retained to validate a supplied execution point against the source
    /// member as well as the resolved operation declaration.
    pub authored_operation: Option<String>,
    /// The profile selection the clause's `using` alias resolved to.
    pub selection: AuthoredProfileSelection,
    /// The context object type `M::T`, by its effective identity.
    pub context: EffectiveId,
    /// The operation a `pre` or `post` clause names; `None` for an
    /// invariant.
    pub operation: Option<ClauseOperation>,
    /// The `DeclarationKey` of the resolved operation a `pre` or `post`
    /// clause names, the key the unit's operation bodies and clauses join on
    /// (FR-103, FR-302); `None` for an invariant.
    pub operation_key: Option<filament_checked::key::DeclarationKey>,
    /// Accepted caller-supplied execution point, absent when no binding was
    /// supplied for this clause (FR-104-AC-15).
    pub execution_point: Option<crate::value::member::AcceptedPoint>,
    /// The context's population domain, the assembler's own resolution
    /// (FR-104 "Resolution", "Requirements"): the one population with no
    /// maximum whose member types cover `context`, by conformance
    /// (FR-084's `allInstances<T>`); `None` when none does.
    pub context_population: Option<PopulationDomain>,
    /// The population domain of the type declaring the operation a `pre` or
    /// `post` clause names, resolved the same way; `None` for an invariant,
    /// or when the declaring type shares no population.
    pub frame_population: Option<PopulationDomain>,
    /// The body.
    pub body: Expression,
    /// The form's spans: the declaration's, and one per body node.
    pub spans: DeclarationSpans,
    /// The guarded clock places whose presence the body reads: a
    /// postcondition's `present(self.v)` that FR-230 keeps in its body
    /// (FSpec FR-322 `CW-05`); empty otherwise.
    pub presence_places: Vec<super::timed_model::PresencePlace>,
    /// Original CW-05 classifier result; not an evaluator/profile decision.
    pub(crate) presence_only_postcondition: bool,
}

impl StateClauseDeclaration {
    /// What the `ProtocolClause` family's check reads of this clause.
    fn view(&self) -> ClauseView<'_> {
        ClauseView {
            source_owner: self.source_owner.as_ref(),
            kind: self.kind,
            complete_value: is_complete_value(&self.selection),
            context: Some(self.context.clone()),
            receiver: Some(("self", ValueType::Reference(self.context.clone()))),
            operation: self.operation.as_ref(),
            authored_operation: self.authored_operation.as_deref(),
            context_population: self.context_population.clone(),
            frame_population: self.frame_population.clone(),
            binders: &[],
            presence_places: &self.presence_places,
            body: &self.body,
        }
    }
}

/// Whether `selection`'s requires closure includes the complete-value layer.
pub(crate) fn is_complete_value(selection: &AuthoredProfileSelection) -> bool {
    let Some(layer) =
        crate::value::layer::HeaderLayer::from_identity(&selection.selection.identity)
    else {
        return false;
    };
    crate::value::layer::HeaderLayer::closure(&[layer])
        .contains(&crate::value::layer::HeaderLayer::ValueComplete)
}

/// What [`check_clause`] reads of a clause: a unit's state clause
/// ([`StateClauseDeclaration::view`]) or a domain package operation's kept
/// `requires`/`ensures` (FR-103), which names no profile and so checks under
/// the typer's profile-independent defaults.
pub(crate) struct ClauseView<'a> {
    /// Declaring source unit, when the view came from authored source.
    pub(crate) source_owner: Option<&'a fsl_foundation::source::provenance::RawSourceRef>,
    pub(crate) kind: StateClauseKind,
    /// Whether the selected profile is the complete-value one.
    pub(crate) complete_value: bool,
    /// The object type the clause is about; `None` for a state-graph claim
    /// with no `over` binding.
    pub(crate) context: Option<EffectiveId>,
    /// Slot 0, bound as its name and type: `self` for a state clause, a kept
    /// operation clause and a type invariant, the `over` parameter for a
    /// state-graph claim's predicate. `None` binds nothing (a claim with no
    /// `over`).
    pub(crate) receiver: Option<(&'a str, ValueType)>,
    pub(crate) operation: Option<&'a ClauseOperation>,
    pub(crate) authored_operation: Option<&'a str>,
    pub(crate) context_population: Option<PopulationDomain>,
    pub(crate) frame_population: Option<PopulationDomain>,
    /// Further parameters after the operation's: the collection elements a
    /// timed guard part reads (FR-230 "Quantified reads"); none elsewhere.
    pub(crate) binders: &'a [(String, ValueType)],
    /// The guarded clock places `present(r.f)` may read of an object `r`
    /// (FR-230 "Presence is derived"); none outside a timed predicate.
    pub(crate) presence_places: &'a [super::timed_model::PresencePlace],
    pub(crate) body: &'a Expression,
}

impl ClauseView<'_> {
    /// The clause kind as the typer reads it: `pre(e)` is legal only in a
    /// postcondition.
    fn clause_kind(&self) -> ClauseKind {
        match self.kind {
            StateClauseKind::Invariant | StateClauseKind::Constraint => ClauseKind::Invariant,
            StateClauseKind::Precondition => ClauseKind::Precondition,
            StateClauseKind::Postcondition => ClauseKind::Postcondition,
        }
    }

    /// The observation the clause's own reads take (FR-104).
    fn observation(&self) -> Observation {
        observation_of(self.kind)
    }

    /// `self`, then `result` in a postcondition of an operation that
    /// declares one, then the operation's parameters of a `pre` or `post`
    /// clause, each typed as FR-103 declares it: the slots the body is
    /// typed over, in order. An invariant binds `self` alone.
    fn parameters(&self) -> (Vec<(String, ValueType)>, bool) {
        let mut parameters: Vec<(String, ValueType)> = self
            .receiver
            .iter()
            .map(|(name, value_type)| ((*name).to_owned(), value_type.clone()))
            .collect();
        let Some(operation) = self.operation else {
            parameters.extend(self.binders.iter().cloned());
            return (parameters, false);
        };
        let result = match (self.kind, operation.declaration.result()) {
            (StateClauseKind::Postcondition, Some(result)) => {
                parameters.push(("result".to_owned(), result.clone()));
                true
            }
            _ => false,
        };
        parameters.extend(operation.declaration.parameters().iter().cloned());
        parameters.extend(self.binders.iter().cloned());
        (parameters, result)
    }
}

#[derive(Clone, Copy)]
enum FunctionGraph<'a> {
    Local {
        scope: &'a Scope,
        functions: &'a [&'a CheckedBody],
    },
    Imported {
        graph: &'a super::FslCheckedGraph,
        package: &'a str,
    },
}

impl<'a> FunctionGraph<'a> {
    fn imported(self, callee: &NodeKey) -> Option<&'a super::FslCheckedGraph> {
        match self {
            Self::Local { scope, .. } => scope.imported_graph(callee),
            Self::Imported { graph, .. } => graph.scope.imported_graph(callee),
        }
    }
}

#[derive(Clone, Copy)]
enum FunctionTarget<'a> {
    Local {
        functions: &'a [&'a CheckedBody],
        index: usize,
    },
    Imported {
        graph: &'a super::FslCheckedGraph,
        package: &'a str,
        index: usize,
    },
}

impl<'a> FunctionGraph<'a> {
    fn local_target(self, index: usize) -> FunctionTarget<'a> {
        match self {
            Self::Local { functions, .. } => FunctionTarget::Local { functions, index },
            Self::Imported { graph, package } => FunctionTarget::Imported {
                graph,
                package,
                index,
            },
        }
    }
}

fn enqueue_calls<'a>(
    body: filament_checked::CheckedNode<'a>,
    graph: FunctionGraph<'a>,
    pending: &mut Vec<(FunctionGraph<'a>, FunctionTarget<'a>)>,
) {
    for node in body.descendants() {
        match node.kind() {
            NodeKind::Call { function, .. } => {
                pending.push((graph, graph.local_target(*function)));
            }
            NodeKind::ImportedCall {
                callee, function, ..
            } => {
                if let Some(imported) = graph.imported(callee) {
                    let imported_graph = FunctionGraph::Imported {
                        graph: imported,
                        package: callee.package(),
                    };
                    pending.push((
                        imported_graph,
                        FunctionTarget::Imported {
                            graph: imported,
                            package: callee.package(),
                            index: *function,
                        },
                    ));
                } else {
                    // A checked call with no reachable graph is an
                    // inconsistent checked package; refuse conservatively.
                    pending.push((graph, graph.local_target(usize::MAX)));
                }
            }
            _ => {}
        }
    }
}

/// Whether a checked expression or any function it calls reads an object.
/// The worklist follows each reachable function once, across local and
/// imported checked graphs, so forwarding a reference alone does not count.
fn reads_object_through_calls(
    root: filament_checked::CheckedNode<'_>,
    scope: &Scope,
    functions: &[&CheckedBody],
) -> bool {
    fn has_object_read(root: filament_checked::CheckedNode<'_>) -> bool {
        root.descendants().into_iter().any(|node| {
            matches!(
                node.kind(),
                NodeKind::Attribute { .. }
                    | NodeKind::Navigate { .. }
                    | NodeKind::AllInstances { .. }
                    | NodeKind::Lookup { .. }
                    | NodeKind::Reaches { .. }
                    | NodeKind::ReachesEnd { .. }
                    | NodeKind::Dispatch { .. }
            )
        })
    }

    let local = FunctionGraph::Local { scope, functions };
    let mut pending = Vec::<(FunctionGraph<'_>, FunctionTarget<'_>)>::new();

    if has_object_read(root) {
        return true;
    }
    enqueue_calls(root, local, &mut pending);

    let mut visited = BTreeSet::new();
    while let Some((graph, target)) = pending.pop() {
        let (identity, body) = match (graph, target) {
            (FunctionGraph::Local { .. }, FunctionTarget::Local { functions, index }) => {
                let Some(body) = functions.get(index).copied() else {
                    return true;
                };
                ((None, index.to_string()), body.root())
            }
            (
                FunctionGraph::Imported { graph, package },
                FunctionTarget::Imported {
                    graph: target_graph,
                    package: target_package,
                    index,
                },
            ) if std::ptr::eq(graph, target_graph) && package == target_package => {
                let Some(function) = graph.function_state(index) else {
                    return true;
                };
                ((Some(package), function.name.to_owned()), function.body)
            }
            _ => return true,
        };
        if !visited.insert(identity) {
            continue;
        }
        if has_object_read(body) {
            return true;
        }
        enqueue_calls(body, graph, &mut pending);
    }
    false
}

/// FR-366: checks a type invariant as `check_clause` checks a unit state
/// clause, and returns the checked clause. A type invariant adds no claim or
/// requirement record: its body is kept for evaluation per value.
pub(crate) fn check_type_invariant<'a>(
    invariant: &super::type_invariant::TypeInvariantDeclaration,
    declarations: &ClauseDeclarations<'a>,
    functions: &[&CheckedBody],
    cx: &mut CheckContext<'a, ClauseDeclarations<'a>>,
) -> Result<(super::type_invariant::CheckedTypeInvariant, u64), SemanticCheckRefusal> {
    let typed = check_clause(
        &invariant.view(),
        declarations,
        &mut cx.reborrow(declarations.scope),
    )
    .map_err(|refusal| invariant.refusal(refusal))?;
    // A record or event value is evaluated with no object universe (FR-366
    // "Evaluation per reachable value"), so a read of an object, a
    // relationship or a population has nothing to observe.
    if matches!(invariant.self_type, ValueType::Composite(_))
        && reads_object_through_calls(typed.body.root(), declarations.scope, functions)
    {
        return Err(invariant.refusal(SemanticCheckRefusal {
            location: declarations.location.clone(),
            cause: Box::new(CheckCause::ObjectReadInValueInvariant),
        }));
    }
    Ok((
        super::type_invariant::CheckedTypeInvariant {
            clause: invariant.invariant.clause.clone(),
            owner: invariant.invariant.owner.clone(),
            applies_to: invariant.applies_to.clone(),
            parameters: typed.parameters,
            body: typed.body,
            slots: typed.slots,
            slot_names: typed.slot_names,
            clause_id: invariant.clause_id().map(str::to_owned),
            lowered: None,
        },
        typed.nodes_used,
    ))
}

/// The read-only declarations a state clause checks against.
///
/// The type itself stays `pub`: it is `FamilyContract::Declarations`
/// (`family/contract.rs`), a trait `fsl-eval` and `fsl-package` also
/// implement/consume, so E0446 ("private in public") refuses a
/// `pub(crate)` type here. Its fields are `pub(crate)` (SR-750 FND-012):
/// only `check::mod`'s own state-clause checking constructs or reads one,
/// never a caller outside `fsl-semantics`.
pub struct ClauseDeclarations<'a> {
    pub(crate) scope: &'a Scope,
    pub(crate) signatures: &'a Signatures,
    pub(crate) dispatch_tables: &'a [DispatchTable],
    pub(crate) models: &'a [AdmittedModel],
    pub(crate) checking_limits: CheckingLimits,
    /// The clause body's root location.
    pub(crate) location: &'a Location,
    /// The package's running expression-node total before this clause.
    pub(crate) nodes_used: u64,
    /// The caller's cancellation handle, polled at every node charge of
    /// this clause's check (FR-276).
    pub(crate) cancel: Option<&'a filament_exact::Cancel>,
    /// The staged model type admission, which the clause reads through its
    /// immediate parents while the conformance stage has not yet judged them.
    pub(crate) staged: Option<
        &'a std::cell::RefCell<
            filament_semantic_value::declaration::PendingTypeEnvironment<'static>,
        >,
    >,
    /// The unit that declares the clause, for a unit-level state clause: a
    /// source population is named in its own unit only.
    pub(crate) unit: Option<&'a fsl_foundation::source::provenance::RawSourceRef>,
    /// FR-577 facts of the matching unit preconditions for a postcondition;
    /// empty for every other clause.
    pub(crate) preconditions: &'a [CheckedFacts],
}

impl<'a> ClauseDeclarations<'a> {
    /// A copy of these declarations, for a clause checked at another
    /// location (`ClauseDeclarations { location, ..declarations.at() }`).
    pub(crate) fn at(&self) -> Self {
        Self {
            scope: self.scope,
            signatures: self.signatures,
            dispatch_tables: self.dispatch_tables,
            models: self.models,
            checking_limits: self.checking_limits,
            location: self.location,
            nodes_used: self.nodes_used,
            cancel: self.cancel,
            staged: self.staged,
            unit: self.unit,
            preconditions: self.preconditions,
        }
    }
}

/// One population domain of a requested item (FR-104 "Requirements"): the
/// population's own declared member object type (never the clause's
/// context, which may be one of its proper subtypes, SR-736 FND-010) and
/// its ordinal among its package's population declarations in ascending
/// `DeclarationKey` order.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct PopulationDomain {
    pub(crate) object: EffectiveId,
    pub(crate) ordinal: usize,
    /// The maximum of the unit's authored bound on this population
    /// (FR-380), which makes it a `Population(Some(N))` domain; `None` is
    /// the unbounded `Population(None)` domain.
    pub(crate) maximum: Option<u64>,
}

impl PopulationDomain {
    /// The population's own declared member object type: the type of an
    /// object parameter bound to it, whose instances a model check lists
    /// from the subject's universe (FR-125 Instancing).
    pub fn object(&self) -> EffectiveId {
        self.object.clone()
    }

    /// The authored maximum that makes this population domain bounded.
    #[implements("FR-940-AC-54")]
    pub fn maximum(&self) -> Option<u64> {
        self.maximum
    }
}

/// What an `operation-contract` claim is about.
///
/// `pub`, not narrowed: an enum's own variants cannot carry a narrower
/// visibility than the enum itself, and this enum is `ClauseClaim::subject`
/// (below)'s field type, which must stay reachable wherever `ClauseClaim`
/// is (SR-750 FND-012).
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum ClaimSubject {
    /// The clause itself, keyed by its `claim` occurrence.
    Clause,
    /// The frame of the operation a `pre` or `post` clause names, keyed by
    /// the frame node's own occurrence.
    Frame,
}

/// One `operation-contract` claim of a checked state clause, before
/// lowering keys it (ADR-012 §13.5).
///
/// The type itself stays `pub` (`FamilyContract::Claim`, same reasoning as
/// [`ClauseDeclarations`]); its own field is `pub(crate)` (SR-750 FND-012).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClauseClaim {
    pub(crate) subject: ClaimSubject,
    /// The population domains the item ranges over.
    pub(crate) populations: Vec<PopulationDomain>,
}

/// A state clause checked by [`ProtocolClauseFamily::check`], before
/// lowering keys it.
#[derive(Debug)]
pub struct TypedStateClause {
    pub(crate) kind: StateClauseKind,
    pub(crate) facts: CheckedFacts,
    pub(crate) parameters: Vec<(String, ValueType)>,
    pub(crate) body: CheckedBody,
    pub(crate) slots: usize,
    pub(crate) slot_names: Vec<String>,
    pub(crate) observations: Observations,
    pub(crate) formed_units: filament_semantic_value::quantity::UnitTable,
    pub nodes_used: u64,
    /// The object types whose population domains the claims name, the
    /// context's first.
    pub(crate) population_types: Vec<EffectiveId>,
    pub(crate) claims: Vec<ClauseClaim>,
    /// Whether slot 1 is `result` (FR-104 "Behavior": a postcondition of an
    /// operation with a result binds it there; nothing else does). Carried
    /// as its own typed field, not re-derived by name from `parameters` at
    /// the S6a seam (FR-064's string-edge rule: dispatch on a
    /// parameter's name, not on a typed field the checker already knows,
    /// is exactly the kind of comparison a `#[string_edge]` reader marks,
    /// never an interior evaluator decision).
    pub(crate) has_result: bool,
    /// The authored bound of every bounded population the claims name, the
    /// ones an evaluation refuses above (FR-380-AC-7).
    pub(crate) bounds: Vec<AuthoredBound>,
}

/// The `ProtocolClause` family's state clause production (ADR-012 §15.2,
/// FR-104).
pub struct ProtocolClauseFamily;

/// The one population that covers `object`, by conformance (FR-104,
/// FR-084's `allInstances<T>`: a member type or a proper supertype of it),
/// whether or not the unit authors a bound on it (FR-380): `Ok(None)` when
/// none does, and the populations' keys in ascending `DeclarationKey` order
/// when several do. A domain package population declares no maximum, so
/// every one counts.
pub(crate) fn population_of(
    models: &[AdmittedModel],
    object: EffectiveId,
    types: &TypeEnvironment,
) -> Result<Option<PopulationDomain>, Vec<DeclarationKey>> {
    let mut package_roots = BTreeSet::new();
    let found: Vec<(usize, &DeclarationKey, EffectiveId, Option<&AuthoredBound>)> = models
        .iter()
        .filter(|model| package_roots.insert(model.selection().identity.as_str()))
        .flat_map(|model| model.populations_of(object.clone(), |sub, sup| types.conforms(sub, sup)))
        .collect();
    match found.as_slice() {
        [] => Ok(None),
        // The domain names the population's own covering member type, not
        // `object` (SR-736 FND-010): `Sub` and `ConfigVersion` clauses over
        // `config_history` key the same `PopulationDomain`.
        [(ordinal, _, member, bound)] => Ok(Some(PopulationDomain {
            object: member.clone(),
            ordinal: *ordinal,
            maximum: bound.map(|bound| bound.maximum),
        })),
        many => {
            let mut keys: Vec<DeclarationKey> =
                many.iter().map(|(_, key, _, _)| (*key).clone()).collect();
            keys.sort();
            Err(keys)
        }
    }
}

/// Every population whose member type overlaps `object` by subtyping, in
/// ascending declaration-key order. Temporal requirement records use this
/// relation (FR-336); other population lookups retain their own coverage
/// rules.
pub(crate) fn populations_overlapping(
    models: &[AdmittedModel],
    object: EffectiveId,
    types: &TypeEnvironment,
) -> Vec<PopulationDomain> {
    let mut package_roots = BTreeSet::new();
    let mut found: Vec<(&DeclarationKey, PopulationDomain)> = models
        .iter()
        .filter(|model| package_roots.insert(model.selection().identity.as_str()))
        .flat_map(|model| {
            model.populations_overlapping(object.clone(), |sub, sup| types.conforms(sub, sup))
        })
        .map(|(ordinal, key, member, bound)| {
            (
                key,
                PopulationDomain {
                    object: member,
                    ordinal,
                    maximum: bound.map(|bound| bound.maximum),
                },
            )
        })
        .collect();
    found.sort_by_key(|(key, _)| *key);
    found.into_iter().map(|(_, domain)| domain).collect()
}

/// The object a reachability `node` walks, when it is one: a field edge's
/// owner and reference target type `T` (not its operands' static type,
/// FR-380 "Field-edge reachability"), or an end's near end type `E`
/// (FR-365 "The population a reachability walks").
fn walked_object(node: CheckedNode<'_>, scope: &Scope) -> Option<EffectiveId> {
    match node.kind() {
        NodeKind::Reaches { edge, .. } => Some(edge.owner.clone()),
        NodeKind::ReachesEnd {
            relationship, near, ..
        } => scope.relationships().end_object(relationship, *near),
        _ => None,
    }
}

/// The population each reachability under `root` walks among `models`
/// (FR-104 "Requirements", FR-146 "Claim extent"), or the populations of
/// the first walked object that more than one covers, ascending by
/// `DeclarationKey`.
pub(crate) fn walked_populations(
    root: CheckedNode<'_>,
    models: &[AdmittedModel],
    scope: &Scope,
) -> Result<BTreeSet<PopulationDomain>, Vec<DeclarationKey>> {
    let mut walked = BTreeSet::new();
    for node in root.descendants() {
        if let Some(object) = walked_object(node, scope) {
            walked.extend(population_of(models, object, scope.types())?);
        }
    }
    Ok(walked)
}

/// The domain and authored bound of each population of `named` that the
/// checked `root` names (FR-391 "Requirements").
pub(crate) fn named_domains(
    root: filament_checked::CheckedNode<'_>,
    named: &super::check::NamedScope,
) -> Vec<(PopulationDomain, Option<AuthoredBound>)> {
    root.descendants()
        .into_iter()
        .filter_map(|node| match node.kind() {
            NodeKind::NamedPopulation { population, .. } => named
                .keyed(population)
                .map(|population| (population.domain.clone(), population.bound.clone())),
            _ => None,
        })
        .collect()
}

/// The authored bound (FR-380) of the one population that covers `object`,
/// when the unit bounds it: what a reachability over `object` links to.
fn walked_bound(
    models: &[AdmittedModel],
    object: EffectiveId,
    types: &TypeEnvironment,
) -> Option<AuthoredBound> {
    models
        .iter()
        .flat_map(|model| model.populations_of(object.clone(), |sub, sup| types.conforms(sub, sup)))
        .find_map(|(_, _, _, bound)| bound.cloned())
}

/// `refusal`'s cause attributed to the `StateModel` family.
fn state_model_refusal(refusal: SemanticCheckRefusal) -> SemanticCheckRefusal {
    SemanticCheckRefusal {
        location: refusal.location,
        cause: Box::new(CheckCause::StateModel(Edge::new(
            super::state_model::StateModelRefusal {
                cause: *refusal.cause,
                absent_dereferenced_model_field: false,
                receiver: None,
            },
        ))),
    }
}

/// The ambiguous-population refusal at `location`: `object`'s population
/// cannot be named exactly once (FR-104 "Requirements").
fn ambiguous_population(
    scope: &Scope,
    object: EffectiveId,
    populations: &[DeclarationKey],
    location: &Location,
) -> SemanticCheckRefusal {
    let name = scope
        .types()
        .object_type(object)
        .map_or_else(String::new, |declaration| declaration.name().to_owned());
    let populations: Vec<&str> = populations.iter().map(|key| key.node.as_str()).collect();
    SemanticCheckRefusal {
        location: location.clone(),
        cause: Box::new(CheckCause::AmbiguousName {
            name: format!("{name} ({})", populations.join(", ")),
            loci: vec![location.clone()],
        }),
    }
}

impl FamilyContract for ProtocolClauseFamily {
    type Form = StateClauseDeclaration;
    type Checked = TypedStateClause;
    type Cause = SemanticCheckRefusal;
    type Declarations<'a> = ClauseDeclarations<'a>;
    type Claim = ClauseClaim;

    fn check<'a>(
        form: &StateClauseDeclaration,
        cx: &mut CheckContext<'a, ClauseDeclarations<'a>>,
    ) -> CheckOutcome<TypedStateClause, SemanticCheckRefusal> {
        let declarations = cx.declarations();
        // FR-391: a unit-level state clause's body is a population position.
        let named = super::check::NamedScope::of(
            declarations.models,
            declarations.scope,
            declarations.unit,
        );
        check_clause_in(
            &form.view(),
            declarations,
            &mut cx.reborrow(declarations.scope),
            Some(named),
        )
        .map(Staged::new)
        .map_err(StageFailure::Refused)
    }

    fn requirements(checked: &TypedStateClause) -> Vec<ClauseClaim> {
        if checked.kind == StateClauseKind::Constraint {
            Vec::new()
        } else {
            checked.claims.clone()
        }
    }
}

/// A refused parent read of a clause as the refusal that reports it.
fn parent_slot_refusal(
    failure: super::lowering::ParentSlotFailure,
    location: &Location,
) -> SemanticCheckRefusal {
    use super::lowering::ParentSlotFailure;
    let cause = match failure {
        ParentSlotFailure::Incomplete(incomplete) => CheckCause::ModelIncomplete(incomplete),
        ParentSlotFailure::Pending(failure) => super::pending_refusal(failure),
    };
    SemanticCheckRefusal {
        location: location.clone(),
        cause: Box::new(cause),
    }
}

/// FR-103: checks a kept operation clause as `check_clause` checks a unit
/// state clause. The caller keeps the running node total and reads the
/// body's parameter reads (FR-185); a kept clause adds no checked state
/// clause, so it yields a refusal or nothing else.
pub(crate) fn check_operation_clause<'a>(
    clause: &super::operation_clause::OperationClauseDeclaration,
    declarations: &ClauseDeclarations<'a>,
    cx: &mut CheckContext<'a, ClauseDeclarations<'a>>,
) -> Result<TypedStateClause, SemanticCheckRefusal> {
    check_clause(
        &clause.view(),
        declarations,
        &mut cx.reborrow(declarations.scope),
    )
}

/// Type `form`'s body as a Boolean under its clause kind, give each model
/// read its observation, and check its definedness (FR-104 "Typing",
/// "Observations of reads", "Definedness facts").
pub(crate) fn check_clause(
    form: &ClauseView<'_>,
    input: &ClauseDeclarations<'_>,
    cx: &mut CheckContext<'_, Scope>,
) -> Result<TypedStateClause, SemanticCheckRefusal> {
    check_clause_in(form, input, cx, None)
}

/// [`check_clause`] in a population position (FR-391) that names exactly
/// the populations of `named`: a timed model's predicate names its own
/// model's population (FR-230-AC-58).
pub(crate) fn check_clause_named(
    form: &ClauseView<'_>,
    input: &ClauseDeclarations<'_>,
    cx: &mut CheckContext<'_, Scope>,
    named: super::check::NamedScope,
) -> Result<TypedStateClause, SemanticCheckRefusal> {
    check_clause_in(form, input, cx, Some(named))
}

/// [`check_clause`] in a population position (FR-391) when `named` is
/// given: the body may name the populations of `named`, each a domain of
/// the clause's record.
fn check_clause_in(
    form: &ClauseView<'_>,
    input: &ClauseDeclarations<'_>,
    cx: &mut CheckContext<'_, Scope>,
    named: Option<super::check::NamedScope>,
) -> Result<TypedStateClause, SemanticCheckRefusal> {
    check_clause_typed(form, input, cx, named).map_err(|refusal| {
        // FR-056-AC-43: a clause naming a parameter of its operation that has
        // no checked type reaches an untyped member, not a missing name.
        let CheckCause::MissingName(name) = refusal.cause.as_ref() else {
            return refusal;
        };
        let Some(operation) = form.operation.as_ref() else {
            return refusal;
        };
        let (declaring, operation_name) = operation_reference(operation);
        let untyped = input
            .scope
            .untyped_member(
                &declaring,
                &operation_name,
                super::check::UntypedKind::Operation,
            )
            .and_then(|member| {
                let (_, locus) = member
                    .parameters
                    .iter()
                    .find(|(parameter, _)| parameter == name)?;
                Some(CheckCause::UntypedMember(Box::new(
                    super::refusal::UntypedMemberRefusal {
                        owner: member.owner_name.clone(),
                        member: member.name.clone(),
                        locus: locus.clone(),
                    },
                )))
            });
        match untyped {
            Some(cause) => SemanticCheckRefusal {
                location: refusal.location,
                cause: Box::new(cause),
            },
            None => refusal,
        }
    })
}

fn check_clause_typed(
    form: &ClauseView<'_>,
    input: &ClauseDeclarations<'_>,
    cx: &mut CheckContext<'_, Scope>,
    named: Option<super::check::NamedScope>,
) -> Result<TypedStateClause, SemanticCheckRefusal> {
    let location = input.location;
    let mut nodes = input.nodes_used;
    let (parameters, has_result) = form.parameters();
    let mut typer = Typer::new(
        input.scope,
        input.signatures,
        input.checking_limits,
        &mut nodes,
        form.clause_kind(),
    )
    .with_source_owner(form.source_owner.cloned())
    .with_cancel(input.cancel)
    .with_complete_value(form.complete_value)
    .with_context(cx.reborrow(input.scope));
    if let Some(named) = named.clone() {
        typer = typer.with_named_populations(named);
    }
    if !form.presence_places.is_empty() {
        typer = typer.with_presence_places(form.presence_places.to_vec());
    }
    bind_parameters(&mut typer, &parameters, location)?;
    let mut parent_projections = BTreeMap::new();
    if let (StateClauseKind::Postcondition, Some(operation), Some(staged), Some(context)) = (
        form.kind,
        form.operation.as_ref(),
        input.staged,
        form.context.clone(),
    ) {
        let mut staged = staged.borrow_mut();
        for model in input.models {
            let projected = model
                .parent_projections(context.clone(), operation, &mut staged, u64::MAX)
                .map_err(|failure| parent_slot_refusal(failure, location))?;
            parent_projections.extend(projected);
        }
    }
    typer.enter_state_clause(StateContext {
        parent_projections,
        kind: form.kind,
        operation: form
            .operation
            .map(|operation| operation.declaration.name().to_owned()),
        authored_operation: form.authored_operation.map(str::to_owned),
        self_slot: 0,
        result_slot: has_result.then_some(1),
    });
    // FSpec FR-154-AC-31: the fields a postcondition's operation modifies,
    // with the unit bounds of each, for its assignments `self.f = c`.
    let mut assigned = Vec::new();
    if let (StateClauseKind::Postcondition, Some(operation)) = (form.kind, form.operation) {
        for key in operation.declaration.effect().written_fields() {
            let bounds = input.scope.field_bounds(&key.node);
            if bounds.is_empty() {
                continue;
            }
            for model in input.models {
                let (Some(name), Some(DomainPackageRecord::FieldMember(field))) = (
                    model.original_member_name(key),
                    model.declaration_record(key),
                ) else {
                    continue;
                };
                if let Some(owner) = model.object_type_id(&field.owner) {
                    assigned.push((
                        filament_semantic_value::declaration::FieldRef {
                            owner,
                            name: name.to_owned(),
                        },
                        bounds.to_vec(),
                    ));
                }
            }
        }
    }
    let body = if assigned.is_empty() {
        typer.infer(form.body, Some(&ValueType::Boolean), location)?
    } else {
        typer.infer_assigning(form.body, Some(&ValueType::Boolean), location, &assigned)?
    };
    if body.root().value_type() != &ValueType::Boolean {
        return Err(SemanticCheckRefusal {
            location: location.clone(),
            cause: Box::new(CheckCause::NonBooleanRoot),
        });
    }
    let slots = typer.slots();
    let slot_names = typer.slot_names().to_vec();
    let formed_units = typer.into_formed_units();
    let observations = Observations::of(body.root(), form.observation(), parameters.len());
    let facts = Definedness::new(
        parameters.len(),
        input.dispatch_tables,
        &input.scope.dispatch_operations,
    )
    .with_source_facts(&input.scope.facts)
    .with_observations(&observations)
    .with_preconditions(input.preconditions, usize::from(has_result))
    .check_and_retain(body.root())?;

    // The populations the clause ranges over: its context's, already
    // resolved by the assembler (FR-104 "Resolution"), then each one a
    // `reaches` walks -- unknown until the body is typed, so resolved here
    // (FR-104 "Requirements").
    let mut clause_populations = BTreeSet::new();
    clause_populations.extend(form.context_population.clone());
    // Each reachability, over a relationship end or a field edge, that walks
    // a population with an authored bound (FR-380), to be linked to that
    // bound below.
    let mut linked = Vec::new();
    for node in body.root().descendants() {
        if let Some(object) = walked_object(node, input.scope) {
            let end_form = matches!(node.kind(), NodeKind::ReachesEnd { .. });
            let walked = population_of(input.models, object.clone(), input.scope.types()).map_err(
                |keys| {
                    let refusal =
                        ambiguous_population(input.scope, object.clone(), &keys, node.location());
                    // FR-365: a reachability over an end refuses as a
                    // `StateModel` form; the field form's refusal is unchanged.
                    if end_form {
                        state_model_refusal(refusal)
                    } else {
                        refusal
                    }
                },
            )?;
            if walked
                .clone()
                .is_some_and(|domain| domain.maximum.is_some())
            {
                let bound = walked_bound(input.models, object, input.scope.types());
                linked.extend(bound.map(|bound| (node.id(), bound)));
            }
            clause_populations.extend(walked);
        }
    }
    // FR-391 "Requirements": each population the body names is a domain
    // of the clause's record, with its authored bound.
    let mut named_bounds = Vec::new();
    let mut named_only = BTreeSet::new();
    if let Some(named) = &named {
        for (domain, bound) in named_domains(body.root(), named) {
            if clause_populations.insert(domain.clone()) {
                named_only.insert(domain);
            }
            named_bounds.extend(bound);
        }
    }
    let body = input.scope.facts.link_populations(&body, linked);
    let mut claims = vec![ClauseClaim {
        subject: ClaimSubject::Clause,
        populations: clause_populations.into_iter().collect(),
    }];
    if form.operation.is_some() {
        claims.push(ClauseClaim {
            subject: ClaimSubject::Frame,
            populations: form.frame_population.clone().into_iter().collect(),
        });
    }
    let mut bounds: Vec<AuthoredBound> = claims
        .iter()
        .flat_map(|claim| &claim.populations)
        .filter(|domain| domain.maximum.is_some() && !named_only.contains(*domain))
        .filter_map(|domain| walked_bound(input.models, domain.object.clone(), input.scope.types()))
        .chain(named_bounds)
        .collect();
    bounds.sort_by(|left, right| left.label.cmp(&right.label));
    bounds.dedup();
    let population_types = claims
        .iter()
        .flat_map(|claim| claim.populations.iter().map(|domain| domain.object.clone()))
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    Ok(TypedStateClause {
        kind: form.kind,
        facts,
        parameters,
        body,
        slots,
        slot_names,
        observations,
        formed_units,
        nodes_used: nodes,
        population_types,
        claims,
        has_result,
        bounds,
    })
}

/// One invariant, constraint, precondition or postcondition S3 checked
/// (FR-104 "Outputs"): its kind, context,
/// operation, checked Boolean body with each model read's observation, its
/// node identity and its `claim` occurrence.
pub struct CheckedStateClause {
    pub(crate) name: String,
    pub(crate) kind: StateClauseKind,
    pub(crate) context: EffectiveId,
    pub(crate) operation: Option<ClauseOperation>,
    pub(crate) parameters: Vec<(String, ValueType)>,
    pub(crate) body: CheckedBody,
    pub(crate) slots: usize,
    pub(crate) observations: Observations,
    pub(crate) identity: NodeKey,
    pub(crate) claim: Origin,
    pub(crate) spans: DeclarationSpans,
    pub(crate) has_result: bool,
    pub(crate) bounds: Vec<AuthoredBound>,
    pub(crate) presence_only_postcondition: bool,
}

impl DebugWith for CheckedStateClause {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        let Self {
            name,
            kind,
            context,
            operation,
            parameters,
            body,
            slots,
            observations,
            identity,
            claim,
            spans,
            has_result,
            bounds,
            presence_only_postcondition: _,
        } = self;
        f.debug_struct("CheckedStateClause")
            .field("name", &name)
            .field("kind", &kind)
            .field("context", &context)
            .field("operation", &operation)
            .field("parameters", &parameters)
            .field("body", &body)
            .field("slots", &slots)
            .field("observations", &observations)
            .field("identity", &NodeKeyDebug(identity, table))
            .field("claim", &claim)
            .field("spans", &spans)
            .field("has_result", &has_result)
            .field("bounds", &bounds)
            .finish()
    }
}

impl std::fmt::Debug for CheckedStateClause {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

impl CheckedStateClause {
    /// The authored bound of each bounded population the clause ranges over
    /// (FR-380), ascending by label.
    pub fn population_bounds(&self) -> &[AuthoredBound] {
        &self.bounds
    }

    /// The declared name.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Invariant, precondition or postcondition.
    pub fn kind(&self) -> StateClauseKind {
        self.kind
    }

    /// Whether the clause is an invariant, the kind a refinement's per-step
    /// records take as hypotheses (FR-146).
    pub fn is_invariant(&self) -> bool {
        self.kind == StateClauseKind::Invariant
    }

    /// The observation the clause's own reads take (FR-104, FR-107):
    /// `current` for an invariant, `pre` for a precondition, `post` for a
    /// postcondition.
    pub fn observation(&self) -> Observation {
        observation_of(self.kind)
    }

    /// The context object type `M::T`, by its effective identity.
    pub fn context(&self) -> EffectiveId {
        self.context.clone()
    }

    /// The operation a `pre` or `post` clause names.
    pub fn operation(&self) -> Option<&ClauseOperation> {
        self.operation.as_ref()
    }

    /// `self`, then `result` when bound, then the operation's parameters,
    /// each with its type, in slot order.
    pub fn parameters(&self) -> &[(String, ValueType)] {
        &self.parameters
    }

    /// Whether slot 1 is `result` (a postcondition of an operation with a
    /// declared result; never true for an invariant or a precondition, or
    /// a postcondition of an operation with none). FR-104 "Behavior": the
    /// evaluator (S6a) reads this typed field to decide whether to bind
    /// `result`, instead of comparing a parameter's name.
    pub fn binds_result(&self) -> bool {
        self.has_result
    }

    /// The checked Boolean body.
    pub fn body(&self) -> CheckedNode<'_> {
        self.body.root()
    }

    /// The evaluation slot count.
    pub fn slots(&self) -> usize {
        self.slots
    }

    /// Every model read of the body and the observation it reads at, by
    /// the read's location.
    pub fn reads(&self) -> impl Iterator<Item = (&Location, Observation)> {
        self.observations.iter()
    }

    /// Whether this declaration has a package clause node. A presence-only
    /// postcondition remains its original presence-read expression (CW-05).
    /// The result is retained from the original timed conjunct classifier.
    #[implements("FSpec-FR-322-AC-267")]
    pub fn has_package_clause_node(&self) -> bool {
        !self.presence_only_postcondition
    }

    /// Borrow the original admitted read table for native frame evaluation.
    /// This projects no clause body and creates no observation map.
    #[implements("FR-226-AC-13")]
    pub fn read_observations(&self) -> &BTreeMap<Location, Observation> {
        self.observations.as_map()
    }

    /// The clause's node identity: its `state_clause` node's key. Two
    /// clauses of equal kind, anchor and body share it (FR-104-AC-6).
    pub fn identity(&self) -> NodeKey {
        self.identity.clone()
    }

    /// The clause's node identity, by reference.
    pub fn node(&self) -> &NodeKey {
        &self.identity
    }

    /// The clause's `claim` occurrence of its node (ADR-013 O-07).
    pub fn claim(&self) -> &Origin {
        &self.claim
    }

    /// The span of the whole declaration, from its first keyword to its
    /// closing byte (FSpec FR-322 "Clause declaration regions").
    pub fn declaration_span(&self) -> fsl_foundation::Span {
        self.spans.declaration
    }

    /// FR-391 "Evaluation": each domain-package population the body names,
    /// by its declaration identity, with the observation it is read at, in
    /// body order and once each. FR-106 requires each complete in the
    /// snapshot of its observation.
    pub fn named_reads(&self) -> Vec<(String, Observation)> {
        let mut reads: Vec<(String, Observation)> = Vec::new();
        for node in self.body.root().descendants() {
            let (NodeKind::AllInstances { population } | NodeKind::Lookup { population, .. }) =
                node.kind()
            else {
                continue;
            };
            let NodeKind::NamedPopulation { population, .. } = node.at(*population).kind() else {
                continue;
            };
            let observation = self
                .observations
                .of_read(node.location())
                .unwrap_or_else(|| self.observation());
            let read = (population.node.clone(), observation);
            if !reads.contains(&read) {
                reads.push(read);
            }
        }
        reads
    }
}

/// The `operation-contract` requirement record of one claim (FR-104
/// "Requirements"): its extent over the item's `roots` (each a checked
/// parameter node's key and type, the domains of whose type positions
/// ADR-014 §4 classifies, FR-097) and its population domains, each keyed
/// by its member object type's model node and its ordinal. The record's
/// result is the clause's `Boolean`.
pub(crate) fn record(
    roots: &[(NodeKey, &ValueType)],
    root_prefix: Option<NodeKey>,
    populations: &[(PopulationDomain, NodeKey)],
    boolean: NodeKey,
    types: &TypeEnvironment,
    position_limit: u64,
    references: ModelReferences,
) -> Result<RequirementRecord, ClassifyFailure> {
    let mut domains = BTreeMap::new();
    match root_prefix {
        // The ordinary case: each root already has its own node, exactly
        // what `classify_extent` keys by, so it is reused rather than
        // reimplemented.
        None => {
            let wired: Vec<(filament_exact::NodeKey, &ValueType)> = roots
                .iter()
                .map(|(node, value_type)| (wire(node.clone()), *value_type))
                .collect();
            if let ClaimExtent::Unbounded(unbounded) =
                classify_extent(&wired, types, position_limit)?
            {
                domains.extend(unbounded.iter().map(|(key, kind)| (key.clone(), kind)));
            }
        }
        // A frame has no parameter node of its own: its roots' domains are
        // keyed by the frame node, each under its root's position, so this
        // walks `classify_domains` directly instead.
        Some(frame) => {
            let root_types: Vec<&ValueType> =
                roots.iter().map(|(_, value_type)| *value_type).collect();
            for ((root, path), kind) in classify_domains(&root_types, types, position_limit)? {
                let position = u32::try_from(root).map_err(|_| {
                    ClassifyFailure::Fault(filament_semantic_value::catalog::InternalFault::new(
                        "check.requirements",
                        "type-position-index-past-u32",
                    ))
                })?;
                let mut prefixed = vec![position];
                prefixed.extend(path);
                domains.insert(
                    DomainKey::Node {
                        node: wire(frame.clone()),
                        path: prefixed,
                    },
                    kind,
                );
            }
        }
    }
    for (domain, object) in populations {
        // An authored bound makes the population a `Population(Some(N))`
        // domain, which is not an unbounded domain (FR-380, ADR-014 §4).
        if domain.maximum.is_some() {
            continue;
        }
        domains.insert(
            population_key(domain, object.clone()).map_err(ClassifyFailure::Fault)?,
            DomainKind::Population,
        );
    }
    Ok(RequirementRecord::unguarded(
        Requirements::new(
            Capability::OperationContract,
            ClaimExtent::from_domains(domains),
        ),
        ValueType::Boolean,
        wire(boolean),
        references,
    ))
}

/// The declaring object type and name of `operation`, as a record
/// references it (ADR-017 AR-4).
pub(crate) fn operation_reference(operation: &ClauseOperation) -> (EffectiveId, String) {
    (
        operation.declaring.clone(),
        operation.declaration.name().to_owned(),
    )
}

/// `domain`'s ADR-012 §15.7 key, `object` being its member type's
/// `model`/`object_type` node: the one place a population's key is built,
/// for a requirement record and for `FslCheckedGraph::population_domain`
/// alike.
pub(crate) fn population_key(
    domain: &PopulationDomain,
    object: NodeKey,
) -> Result<DomainKey, filament_semantic_value::catalog::InternalFault> {
    let ordinal = u32::try_from(domain.ordinal).map_err(|_| {
        filament_semantic_value::catalog::InternalFault::new(
            "check.requirements",
            "population-ordinal-past-u32",
        )
    })?;
    Ok(DomainKey::Population {
        member_type: wire(object),
        ordinal,
    })
}

/// `failure` as a refusal at `location`. `limit_cause` is `check`'s one
/// mapping from a stage limit to a checking cause, reused here
/// rather than hand-built, so a state clause's or an attempt's
/// resource-exhausted refusal carries the same kind and region a
/// function's would.
pub(crate) fn classify_refusal(
    failure: ClassifyFailure,
    location: &Location,
) -> SemanticCheckRefusal {
    match failure {
        ClassifyFailure::Limit(exceeded) => SemanticCheckRefusal {
            location: location.clone(),
            cause: Box::new(super::limit_cause(&exceeded)),
        },
        ClassifyFailure::Fault(fault) => SemanticCheckRefusal {
            location: location.clone(),
            cause: Box::new(CheckCause::InternalFault(Box::new(
                KeyFault::UnclassifiedExtent(fault),
            ))),
        },
    }
}

/// The `operation-contract` record of `operation`'s `frame` node (FR-104
/// "Requirements", FR-114 "Requirements"): its roots are the declaring
/// type's `self`, the operation's result and its parameters, each keyed
/// under the frame node. The one function both a `pre`/`post` clause's
/// `ClaimSubject::Frame` claim and a protocol `attempt` compute this record
/// with (SR-770 FND-003), so a clause and an attempt naming one operation
/// always build equal records and the caller's dedup keeps one.
pub(crate) fn frame_record(
    operation: &ClauseOperation,
    frame: NodeKey,
    populations: &[(PopulationDomain, NodeKey)],
    boolean: NodeKey,
    types: &TypeEnvironment,
    position_limit: u64,
    location: &Location,
) -> Result<RequirementRecord, SemanticCheckRefusal> {
    let receiver = ValueType::Reference(operation.declaring.clone());
    let mut roots: Vec<(NodeKey, &ValueType)> = vec![(frame.clone(), &receiver)];
    roots.extend(
        operation
            .declaration
            .result()
            .map(|result| (frame.clone(), result)),
    );
    roots.extend(
        operation
            .declaration
            .parameters()
            .iter()
            .map(|(_, value_type)| (frame.clone(), value_type)),
    );
    let references = ModelReferences::new(
        BTreeSet::new(),
        populations.iter().map(|(domain, _)| domain.clone()),
        Some(operation_reference(operation)),
    );
    record(
        &roots,
        Some(frame),
        populations,
        boolean,
        types,
        position_limit,
        references,
    )
    .map_err(|failure| classify_refusal(failure, location))
}

/// A lowered state clause's claims, each with the node and the `Origin` of
/// the occurrence that keys its record: the clause's own `state_clause`
/// node at its `claim` occurrence, or its operation's `frame` node at that
/// operation's own occurrence (FR-104-AC-5: two operations never share one,
/// even when their frame nodes' content coincides -- see
/// [`super::lowering::Lowering::frame_occurrence`]).
pub(crate) struct KeyedClaim {
    pub(crate) node: NodeKey,
    pub(crate) origin: Origin,
    pub(crate) record: RequirementRecord,
}

/// The records of `clause`'s claims, once `lowered` has keyed its nodes.
/// `claim` is the clause's own `claim` occurrence (ADR-013 O-07), reused for
/// every `ClaimSubject::Clause` record.
#[allow(clippy::too_many_arguments)]
pub(crate) fn clause_records(
    clause: &TypedStateClause,
    claims: &[ClauseClaim],
    form: &StateClauseDeclaration,
    lowered: &LoweredClause,
    clause_key: &NodeKey,
    claim: &Origin,
    types: &TypeEnvironment,
    position_limit: u64,
    location: &Location,
) -> Result<Vec<KeyedClaim>, SemanticCheckRefusal> {
    let object_of = |object: EffectiveId| {
        clause
            .population_types
            .iter()
            .position(|named| *named == object)
            .and_then(|at| lowered.population_objects.get(at).cloned())
    };
    let unkeyable = || SemanticCheckRefusal {
        location: location.clone(),
        cause: Box::new(CheckCause::InternalFault(Box::new(
            KeyFault::UnkeyableRequirements,
        ))),
    };
    let classify = |failure: ClassifyFailure| classify_refusal(failure, location);
    let mut keyed = Vec::with_capacity(claims.len());
    for entry in claims {
        let populations: Vec<(PopulationDomain, NodeKey)> = entry
            .populations
            .iter()
            .map(|domain| object_of(domain.object.clone()).map(|object| (domain.clone(), object)))
            .collect::<Option<_>>()
            .ok_or_else(unkeyable)?;
        match entry.subject {
            ClaimSubject::Clause => {
                let roots: Vec<(NodeKey, &ValueType)> = lowered
                    .parameters
                    .iter()
                    .cloned()
                    .zip(clause.parameters.iter().map(|(_, value_type)| value_type))
                    .collect();
                let references = ModelReferences::new(
                    body_objects(clause.body.root()),
                    populations.iter().map(|(domain, _)| domain.clone()),
                    form.operation.as_ref().map(operation_reference),
                );
                let record = record(
                    &roots,
                    None,
                    &populations,
                    lowered.boolean.clone(),
                    types,
                    position_limit,
                    references,
                )
                .map_err(classify)?;
                // FSL FR-962: an `invariant` clause's record is the one
                // `operation-contract` form EN-1 may decide.
                let record =
                    if form.kind == filament_semantic_value::temporal::StateClauseKind::Invariant {
                        record.of_invariant_clause()
                    } else {
                        record
                    };
                keyed.push(KeyedClaim {
                    node: clause_key.clone(),
                    origin: claim.clone(),
                    record,
                });
            }
            ClaimSubject::Frame => {
                let (Some(binding), Some(operation)) = (lowered.binding.as_ref(), &form.operation)
                else {
                    return Err(unkeyable());
                };
                let record = frame_record(
                    operation,
                    binding.frame.clone(),
                    &populations,
                    lowered.boolean.clone(),
                    types,
                    position_limit,
                    location,
                )?;
                keyed.push(KeyedClaim {
                    node: binding.frame.clone(),
                    origin: binding.frame_origin.clone(),
                    record,
                });
            }
        }
    }
    Ok(keyed)
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod tests {
    use filament_exact::Role;
    use ix_trace_rs::trace;

    use super::*;
    use crate::check::identity::ModelCorrespondence;
    use crate::model::domain_package::OperationEffect;

    fn node_key(fill: u8) -> NodeKey {
        filament_exact::NodeKey::new(
            "fixture".to_owned(),
            vec![filament_exact::PathSegment::Text(format!("n{fill}"))],
            0,
        )
        .expect("a fixture key")
    }

    fn declaration_key(node: &str) -> DeclarationKey {
        DeclarationKey {
            package: "test/orders".to_owned(),
            node: node.to_owned(),
        }
    }

    /// TC-248 (FR-088-AC-2), re-homed onto the live frame representations
    /// (ADR-017 §6 TK-3) from the retired `check::identity::{Frame,
    /// FrameSubjects, ResolvedFrameSubjects}` -- a third, dead frame
    /// representation only its own test ever read. The two live
    /// representations split the old test's two claims:
    ///
    /// - A [`CheckedOperationFrame`]'s own identity node (its `anchor`)
    ///   resolves to a `DeclarationKey` only by reading the recorded
    ///   [`ModelCorrespondence`] -- never re-derived by name or by any other
    ///   means -- and a node absent from that correspondence resolves to
    ///   `None` rather than falling back to a search (R-05).
    /// - The frame's declared subjects ([`OperationEffect`]'s `modifies`/
    ///   `creates`/`deletes`) are read straight off the operation's own
    ///   declaration, carried unchanged from the domain package (FR-151):
    ///   they are already `DeclarationKey`s, never re-resolved through the
    ///   correspondence at all. See `fsl_replay::spine::clause::tests` for
    ///   the companion real-checker coverage of `resolve_declaration`
    ///   against a genuine `PackageDeclarations::check` run.
    #[trace("TC-248", "FR-088-AC-2")]
    #[test]
    fn frame_subjects_resolve_only_through_the_recorded_correspondence() {
        let modifies_decl = declaration_key("Order.status");
        let creates_decl = declaration_key("Order");
        let context_decl = declaration_key("Order");

        let effect = OperationEffect {
            modifies: vec![modifies_decl.clone()],
            creates: vec![creates_decl.clone()],
            deletes: Vec::new(),
            ..Default::default()
        };
        let operation = ClauseOperation {
            declaring: filament_exact::EffectiveId::new(
                None,
                filament_exact::OriginalDeclarationKey::new("fixture", "o9"),
            ),
            declaration: OperationDeclaration::new("ship", Vec::new(), None, effect),
        };
        let frame = CheckedOperationFrame {
            operation,
            anchor: node_key(1),
            frame: node_key(2),
            frame_origin: Origin::new(Role::new("state"), 0),
        };

        // Step 2: the frame's declared subjects are read straight off the
        // operation's own effect, unchanged from the domain package --
        // never re-derived from `anchor`/`frame` or any node search.
        let declared = frame.operation().declaration.effect();
        assert_eq!(declared.modifies, vec![modifies_decl.clone()]);
        assert_eq!(declared.creates, vec![creates_decl.clone()]);
        assert!(declared.deletes.is_empty());

        // Step 3: the frame's own anchor node resolves to its
        // DeclarationKey only by reading the recorded correspondence.
        let mut correspondence = ModelCorrespondence::default();
        assert_eq!(
            correspondence.record(frame.anchor(), context_decl.clone()),
            Ok(())
        );
        assert_eq!(correspondence.resolve(frame.anchor()), Some(&context_decl));

        // Step 4 (adverse): a correspondence rebuilt without that entry
        // (simulating a stale/incomplete correspondence) resolves the same
        // node to `None`; `resolve` has no other source to fall back to.
        let stale = ModelCorrespondence::default();
        assert_eq!(stale.resolve(frame.anchor()), None);

        // Step 5: a freshly rebuilt correspondence with the entry
        // reproduces exactly step 3's resolution.
        let mut rebuilt = ModelCorrespondence::default();
        assert_eq!(rebuilt.record(frame.anchor(), context_decl.clone()), Ok(()));
        assert_eq!(rebuilt.resolve(frame.anchor()), Some(&context_decl));
    }
}
