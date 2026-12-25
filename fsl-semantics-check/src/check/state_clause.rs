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
use filament_checked::model::operation::ClauseOperation;
use filament_checked::model::population::PopulationDomain;
use filament_checked::node::{AuthoredBound, NodeKind};
use std::collections::{BTreeMap, BTreeSet};

use filament_exact::{EffectiveId, NodeKey, Origin, ValueType};
use filament_semantic_value::bound::DomainKey;
use filament_semantic_value::temporal::StateClauseKind;
use fsl_forms::{ClauseKind, DeclarationSpans, Expression};
use fsl_foundation::diagnostic::{StageFailure, Staged};
use fsl_foundation::selection::AuthoredProfileSelection;

use super::check::{bind_parameters, Signatures, StateContext, Typer};
use super::claims::{wire, RequirementRecord};
use super::facts::{CheckedFacts, Definedness};
use super::lowering::{AdmittedModel, LoweredClause};
use super::references::{body_objects, ModelReferences};
use super::refusal::{CheckCause, KeyFault, SemanticCheckRefusal};
use super::Scope;
use crate::check::observations_of;
use crate::family::{
    classify_domains, classify_extent, CheckContext, CheckOutcome, ClaimExtent, ClassifyFailure,
    FamilyContract, Requirements,
};
use crate::model::domain_package::DomainPackageRecord;
use filament_checked::key::DeclarationKey;
use filament_checked::model::capability::Capability;
use filament_checked::model::dispatch::DispatchTable;
use filament_checked::model::observation::Observation;
use filament_checked::model::observation::Observations;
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

/// One protocol `attempt` the FR-091 assembler admitted (FR-114
/// "Behavior"): its operation resolved exactly as a `pre`/`post` clause's own
/// (FR-104), by the same assembler pass that resolves
/// [`StateClauseDeclaration`]s, so an attempt's operation and a clause's
/// operation naming the same `M::T::op` always agree on identity. The
/// `contracts` list stays on the attempt's own S2 form
/// (`fsl_forms::AttemptForm::contracts`, unresolved): checking it needs the
/// unit's other state clauses, which are checked at S3, not the assembler
/// (`check::protocol_clause` binds it).
#[derive(Debug, Eq, PartialEq)]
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
#[derive(Debug)]
pub struct StateClauseDeclaration {
    /// Invariant, constraint, precondition or postcondition.
    pub kind: StateClauseKind,
    /// The declared clause name.
    pub name: String,
    /// The source declaring this clause, for FR-480 source-local imports.
    pub source_owner: Option<fsl_foundation::source::provenance::RawSourceRef>,
    /// The record whose `filament` fence authored this clause; its domain
    /// qualifies the body's names (FR-355, FR-366). `None` for a unit's own.
    pub record_owner: Option<filament_checked::key::DeclarationKey>,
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
            domain_owner: self.record_owner.as_ref(),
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
    /// The original type whose package qualifies a carried clause's names.
    pub(crate) domain_owner: Option<&'a DeclarationKey>,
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
    /// Each type is copied under `exact`.
    fn parameters(
        &self,
        exact: super::exact_ops::Exact<'_>,
    ) -> Result<(Vec<(String, ValueType)>, bool), filament_exact::Stop> {
        let (bounds, storage) = (exact.bounds(), exact.storage());
        let copy = |named: &[(String, ValueType)]| {
            super::declaration_copy::parameters(named, bounds, storage)
        };
        let mut parameters: Vec<(String, ValueType)> = Vec::new();
        for (name, value_type) in self.receiver.iter() {
            parameters.push((
                (*name).to_owned(),
                value_type.checked_copy(bounds, storage)?,
            ));
        }
        let Some(operation) = self.operation else {
            parameters.extend(copy(self.binders)?);
            return Ok((parameters, false));
        };
        let result = match (self.kind, operation.declaration().result()) {
            (StateClauseKind::Postcondition, Some(result)) => {
                parameters.push(("result".to_owned(), result.checked_copy(bounds, storage)?));
                true
            }
            _ => false,
        };
        parameters.extend(copy(operation.declaration().parameters())?);
        parameters.extend(copy(self.binders)?);
        Ok((parameters, result))
    }
}

#[derive(Clone, Copy)]
enum FunctionGraph<'a> {
    Local {
        scope: &'a Scope,
        functions: &'a [&'a CheckedBody],
    },
    Imported {
        graph: &'a super::SourceCheckedGraph,
        package: &'a str,
    },
}

impl<'a> FunctionGraph<'a> {
    fn imported(self, callee: &NodeKey) -> Option<&'a super::SourceCheckedGraph> {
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
        graph: &'a super::SourceCheckedGraph,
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
                let Some(function) = graph.checked().functions().function_state(index) else {
                    return true;
                };
                ((Some(package), function.name().to_owned()), function.body())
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
) -> Result<(super::type_invariant::TypeInvariantDraft, u64), SemanticCheckRefusal> {
    let view = invariant
        .view(cx.exec.bounds(), cx.exec.storage())
        .map_err(|stop| super::stage_exec::stop_refusal(declarations.location, &stop))?;
    let typed = check_clause(&view, declarations, &mut cx.reborrow(declarations.scope))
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
        super::type_invariant::TypeInvariantDraft {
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
    pub(crate) staged: Option<&'a dyn super::check::StagedReads>,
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
    /// The complete census for a state constraint: every population whose
    /// declared member type overlaps its anchor, plus the condition reads.
    /// `None` for clauses whose evaluator population authority is unchanged.
    pub(crate) census_populations: Option<Vec<PopulationDomain>>,
    /// Populations walked or named by a state-constraint condition. The
    /// package bound projection uses this set; its context-only population
    /// remains represented by the census maximum instead.
    pub(crate) bound_populations: Option<Vec<PopulationDomain>>,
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
/// whether or not the unit authors a bound on it (FR-380): `Ok(Ok(None))`
/// when none does, and the populations' keys in ascending `DeclarationKey`
/// order when several do. A domain package population declares no maximum,
/// so every one counts. Conformance runs under `exact`; its stop is the
/// outer error.
pub(crate) fn population_of(
    models: &[AdmittedModel],
    object: EffectiveId,
    types: &TypeEnvironment,
    exact: super::exact_ops::Exact<'_>,
) -> Result<Result<Option<PopulationDomain>, Vec<DeclarationKey>>, filament_exact::Stop> {
    let tables: Vec<_> = models
        .iter()
        .map(|model| {
            (
                model.declaration_table(),
                model.authored_population_bounds(),
            )
        })
        .collect();
    let candidates = fsl_semantics_model::model::state::population_candidates(
        &tables,
        object,
        types,
        exact.bounds(),
        exact.storage(),
    )?;
    Ok(candidates.map(|candidate| {
        candidate.map(|(member, ordinal, maximum)| {
            filament_checked::construct::population_domain(member, ordinal, maximum)
        })
    }))
}

/// Every population whose member type overlaps `object` by subtyping, in
/// ascending declaration-key order. Temporal requirement records use this
/// relation (FR-336); other population lookups retain their own coverage
/// rules. Conformance runs under `exact`.
pub(crate) fn populations_overlapping(
    models: &[AdmittedModel],
    object: EffectiveId,
    types: &TypeEnvironment,
    exact: super::exact_ops::Exact<'_>,
) -> Result<Vec<PopulationDomain>, filament_exact::Stop> {
    let tables: Vec<_> = models
        .iter()
        .map(|model| {
            (
                model.declaration_table(),
                model.authored_population_bounds(),
            )
        })
        .collect();
    let candidates = fsl_semantics_model::model::state::overlapping_population_candidates(
        &tables,
        object,
        types,
        exact.bounds(),
        exact.storage(),
    )?;
    Ok(candidates
        .into_iter()
        .map(|(member, ordinal, maximum)| {
            filament_checked::construct::population_domain(member, ordinal, maximum)
        })
        .collect())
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
/// `DeclarationKey`. Conformance runs under `exact`; its stop is the outer
/// error.
pub(crate) fn walked_populations(
    root: CheckedNode<'_>,
    models: &[AdmittedModel],
    scope: &Scope,
    exact: super::exact_ops::Exact<'_>,
) -> Result<Result<BTreeSet<PopulationDomain>, Vec<DeclarationKey>>, filament_exact::Stop> {
    let mut walked = BTreeSet::new();
    for node in root.descendants() {
        if let Some(object) = walked_object(node, scope) {
            match population_of(models, object, scope.types(), exact)? {
                Ok(domain) => walked.extend(domain),
                Err(keys) => return Ok(Err(keys)),
            }
        }
    }
    Ok(Ok(walked))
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
    object: &EffectiveId,
    types: &TypeEnvironment,
    exact: super::exact_ops::Exact<'_>,
) -> Result<Option<AuthoredBound>, filament_exact::Stop> {
    for model in models {
        let covering = model.populations_of(object.clone(), |sub, sup| {
            types.conforms(sub, sup, exact.bounds(), exact.storage())
        })?;
        if let Some(bound) = covering.into_iter().find_map(|(_, _, _, bound)| bound) {
            return Ok(Some(bound.clone()));
        }
    }
    Ok(None)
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
            Some(&form.spans.body),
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
        ParentSlotFailure::Incomplete(incomplete) => {
            CheckCause::ModelIncomplete(Box::new(incomplete))
        }
        ParentSlotFailure::Pending(failure) => super::pending_refusal(failure),
        ParentSlotFailure::Stopped(stop) => CheckCause::Stopped(stop),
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
    check_clause_in(form, input, cx, None, None)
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
    check_clause_in(form, input, cx, Some(named), None)
}

/// [`check_clause`] in a population position (FR-391) when `named` is
/// given: the body may name the populations of `named`, each a domain of
/// the clause's record.
fn check_clause_in(
    form: &ClauseView<'_>,
    input: &ClauseDeclarations<'_>,
    cx: &mut CheckContext<'_, Scope>,
    named: Option<super::check::NamedScope>,
    authoring_spans: Option<&fsl_forms::ExpressionSpans>,
) -> Result<TypedStateClause, SemanticCheckRefusal> {
    check_clause_typed(form, input, cx, named, authoring_spans).map_err(|refusal| {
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

#[implements("FSpec-FR-322-AC-682", "FSpec-FR-322-AC-683")]
fn check_clause_typed(
    form: &ClauseView<'_>,
    input: &ClauseDeclarations<'_>,
    cx: &mut CheckContext<'_, Scope>,
    named: Option<super::check::NamedScope>,
    authoring_spans: Option<&fsl_forms::ExpressionSpans>,
) -> Result<TypedStateClause, SemanticCheckRefusal> {
    let location = input.location;
    let mut nodes = input.nodes_used;
    let stopped = |stop: filament_exact::Stop| super::stage_exec::stop_refusal(location, &stop);
    let (parameters, has_result) = form
        .parameters(super::exact_ops::Exact::new(
            cx.exec.bounds(),
            cx.exec.storage(),
        ))
        .map_err(stopped)?;
    let mut typer = Typer::new(
        input.scope,
        input.signatures,
        input.checking_limits,
        &mut nodes,
        form.clause_kind(),
    )
    .with_source_owner(form.source_owner.cloned())
    .with_domain_owner(form.domain_owner)
    .with_cancel(input.cancel)
    .with_complete_value(form.complete_value)
    .with_authoring_spans(authoring_spans)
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
        let mut failed = None;
        staged.read(&mut |staged| {
            for model in input.models {
                match model.parent_projections(
                    context.clone(),
                    operation,
                    staged,
                    u64::MAX,
                    super::exact_ops::Exact::new(typer.bounds(), typer.storage()),
                ) {
                    Ok(projected) => parent_projections.extend(projected),
                    Err(failure) => {
                        failed = Some(parent_slot_refusal(failure, location));
                        return;
                    }
                }
            }
        });
        if let Some(refusal) = failed {
            return Err(refusal);
        }
    }
    typer.enter_state_clause(StateContext {
        parent_projections,
        kind: form.kind,
        operation: form
            .operation
            .map(|operation| operation.declaration().name().to_owned()),
        authored_operation: form.authored_operation.map(str::to_owned),
        self_slot: 0,
        result_slot: has_result.then_some(1),
    });
    // FSpec FR-154-AC-31: the fields a postcondition's operation modifies,
    // with the unit bounds of each, for its assignments `self.f = c`.
    let mut assigned = Vec::new();
    if let (StateClauseKind::Postcondition, Some(operation)) = (form.kind, form.operation) {
        for key in operation.declaration().effect().written_fields() {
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
    let observations = observations_of(body.root(), form.observation(), parameters.len());
    let exact = super::exact_ops::Exact::new(cx.exec.bounds(), cx.exec.storage());
    let facts = Definedness::new(
        parameters.len(),
        input.dispatch_tables,
        &input.scope.dispatch_operations,
        exact,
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
    let mut bound_populations = BTreeSet::new();
    for node in body.root().descendants() {
        if let Some(object) = walked_object(node, input.scope) {
            let end_form = matches!(node.kind(), NodeKind::ReachesEnd { .. });
            let walked = population_of(input.models, object.clone(), input.scope.types(), exact)
                .map_err(stopped)?
                .map_err(|keys| {
                    let refusal =
                        ambiguous_population(input.scope, object.clone(), &keys, node.location());
                    // FR-365: a reachability over an end refuses as a
                    // `StateModel` form; the field form's refusal is unchanged.
                    if end_form {
                        state_model_refusal(refusal)
                    } else {
                        refusal
                    }
                })?;
            if walked
                .clone()
                .is_some_and(|domain| domain.maximum().is_some())
            {
                let bound = walked_bound(
                    input.models,
                    &object,
                    input.scope.types(),
                    super::exact_ops::Exact::new(cx.exec.bounds(), cx.exec.storage()),
                )
                .map_err(|stop| super::stage_exec::stop_refusal(location, &stop))?;
                linked.extend(bound.map(|bound| (node.id(), bound)));
            }
            bound_populations.extend(walked.clone());
            clause_populations.extend(walked);
        }
    }
    // FR-391 "Requirements": each population the body names is a domain
    // of the clause's record, with its authored bound.
    let mut named_bounds = Vec::new();
    let mut named_only = BTreeSet::new();
    if let Some(named) = &named {
        for (domain, bound) in named_domains(body.root(), named) {
            bound_populations.insert(domain.clone());
            if clause_populations.insert(domain.clone()) {
                named_only.insert(domain);
            }
            named_bounds.extend(bound);
        }
    }
    let body = input
        .scope
        .facts
        .link_populations(&body, linked, exact)
        .map_err(stopped)?;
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
    let mut bounds: Vec<AuthoredBound> = Vec::new();
    for domain in claims
        .iter()
        .flat_map(|claim| &claim.populations)
        .filter(|domain| domain.maximum().is_some() && !named_only.contains(*domain))
    {
        bounds.extend(
            walked_bound(
                input.models,
                &domain.object(),
                input.scope.types(),
                super::exact_ops::Exact::new(cx.exec.bounds(), cx.exec.storage()),
            )
            .map_err(|stop| super::stage_exec::stop_refusal(location, &stop))?,
        );
    }
    bounds.extend(named_bounds);
    bounds.sort_by(|left, right| left.label.cmp(&right.label));
    bounds.dedup();
    let census_populations = if form.kind == StateClauseKind::Constraint {
        let context = form.context.as_ref().ok_or_else(|| SemanticCheckRefusal {
            location: location.clone(),
            cause: Box::new(CheckCause::InternalFault(Box::new(
                KeyFault::UnresolvedDraft,
            ))),
        })?;
        let mut populations: BTreeSet<_> = claims
            .iter()
            .filter(|claim| claim.subject == ClaimSubject::Clause)
            .flat_map(|claim| claim.populations.iter().cloned())
            .collect();
        populations.extend(
            populations_overlapping(input.models, context.clone(), input.scope.types(), exact)
                .map_err(stopped)?,
        );
        Some(populations.into_iter().collect())
    } else {
        None
    };
    let population_types = claims
        .iter()
        .flat_map(|claim| {
            claim
                .populations
                .iter()
                .map(|domain| domain.object().clone())
        })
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
        census_populations,
        bound_populations: (form.kind == StateClauseKind::Constraint)
            .then(|| bound_populations.into_iter().collect()),
        has_result,
        bounds,
    })
}

/// FR-391 "Evaluation": each domain-package population the body of `clause`
/// names, by its declaration identity, with the observation it is read at, in
/// body order and once each. FR-106 requires each complete in the snapshot of
/// its observation.
pub fn state_clause_named_reads(
    clause: &filament_checked::model::state_clause::CheckedStateClause,
) -> Vec<(String, Observation)> {
    let mut reads: Vec<(String, Observation)> = Vec::new();
    for node in clause.body().root().descendants() {
        let (NodeKind::AllInstances { population } | NodeKind::Lookup { population, .. }) =
            node.kind()
        else {
            continue;
        };
        let NodeKind::NamedPopulation { population, .. } = node.at(*population).kind() else {
            continue;
        };
        let observation = clause
            .read_observations()
            .get(node.location())
            .copied()
            .unwrap_or_else(|| clause.observation());
        let read = (population.node.clone(), observation);
        if !reads.contains(&read) {
            reads.push(read);
        }
    }
    reads
}

/// The `operation-contract` requirement record of one claim (FR-104
/// "Requirements"): its extent over the item's `roots` (each a checked
/// parameter node's key and type, the domains of whose type positions
/// ADR-014 §4 classifies, FR-097) and its population domains, each keyed
/// by its member object type's model node and its ordinal. The record's
/// result is the clause's `Boolean`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn record(
    roots: &[(NodeKey, &ValueType)],
    root_prefix: Option<NodeKey>,
    populations: &[(PopulationDomain, NodeKey)],
    boolean: NodeKey,
    types: &TypeEnvironment,
    position_limit: u64,
    references: ModelReferences,
    exact: super::exact_ops::Exact<'_>,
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
            if let ClaimExtent::Unbounded(unbounded) = classify_extent(
                &wired,
                types,
                position_limit,
                exact.bounds(),
                exact.storage(),
            )? {
                domains.extend(unbounded.iter().map(|(key, kind)| (key.clone(), kind)));
            }
        }
        // A frame has no parameter node of its own: its roots' domains are
        // keyed by the frame node, each under its root's position, so this
        // walks `classify_domains` directly instead.
        Some(frame) => {
            let root_types: Vec<&ValueType> =
                roots.iter().map(|(_, value_type)| *value_type).collect();
            for ((root, path), kind) in classify_domains(
                &root_types,
                types,
                position_limit,
                exact.bounds(),
                exact.storage(),
            )? {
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
        if domain.maximum().is_some() {
            continue;
        }
        domains.insert(
            population_key(domain, object.clone()).map_err(ClassifyFailure::Fault)?,
            DomainKind::Population,
        );
    }
    RequirementRecord::unguarded(
        Requirements::new(
            Capability::OperationContract,
            ClaimExtent::from_domains(domains),
        ),
        ValueType::Boolean,
        wire(boolean),
        references,
        exact,
    )
    .map_err(ClassifyFailure::Stopped)
}

/// The declaring object type and name of `operation`, as a record
/// references it (ADR-017 AR-4).
pub(crate) fn operation_reference(operation: &ClauseOperation) -> (EffectiveId, String) {
    (
        operation.declaring().clone(),
        operation.declaration().name().to_owned(),
    )
}

/// `domain`'s ADR-012 §15.7 key, `object` being its member type's
/// `model`/`object_type` node: the one place a population's key is built,
/// for a requirement record and for `SourceCheckedGraph::population_domain`
/// alike.
pub(crate) fn population_key(
    domain: &PopulationDomain,
    object: NodeKey,
) -> Result<DomainKey, filament_semantic_value::catalog::InternalFault> {
    let ordinal = u32::try_from(domain.ordinal()).map_err(|_| {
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
        // A stop is the observed cause, never an unclassified extent.
        ClassifyFailure::Stopped(stop) => super::stage_exec::stop_refusal(location, &stop),
    }
}

/// The `operation-contract` record of `operation`'s `frame` node (FR-104
/// "Requirements", FR-114 "Requirements"): its roots are the declaring
/// type's `self`, the operation's result and its parameters, each keyed
/// under the frame node. The one function both a `pre`/`post` clause's
/// `ClaimSubject::Frame` claim and a protocol `attempt` compute this record
/// with (SR-770 FND-003), so a clause and an attempt naming one operation
/// always build equal records and the caller's dedup keeps one.
#[allow(clippy::too_many_arguments)]
pub(crate) fn frame_record(
    operation: &ClauseOperation,
    frame: NodeKey,
    populations: &[(PopulationDomain, NodeKey)],
    boolean: NodeKey,
    types: &TypeEnvironment,
    position_limit: u64,
    location: &Location,
    exact: super::exact_ops::Exact<'_>,
) -> Result<RequirementRecord, SemanticCheckRefusal> {
    let receiver = ValueType::Reference(operation.declaring().clone());
    let mut roots: Vec<(NodeKey, &ValueType)> = vec![(frame.clone(), &receiver)];
    roots.extend(
        operation
            .declaration()
            .result()
            .map(|result| (frame.clone(), result)),
    );
    roots.extend(
        operation
            .declaration()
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
        exact,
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
    exact: super::exact_ops::Exact<'_>,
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
            .map(|domain| object_of(domain.object().clone()).map(|object| (domain.clone(), object)))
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
                    exact,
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
                    exact,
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
    use ix_trace_rs::trace;

    use super::*;
    use filament_checked::construct::{model_correspondence, record_correspondence};
    use filament_checked::model::domain_package::OperationEffect;

    fn node_key(fill: u8) -> NodeKey {
        crate::check::test_exact::node_key_of(
            "fixture",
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
    ///   `ModelCorrespondence` -- never re-derived by name or by any other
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
        let operation = filament_checked::construct::clause_operation(
            crate::check::test_exact::effective_id(None, "fixture", "o9"),
            filament_checked::construct::operation_declaration("ship", Vec::new(), None, effect),
        );
        let frame = filament_checked::construct::checked_operation_frame(
            operation,
            node_key(1),
            node_key(2),
            crate::check::test_exact::origin("state", 0),
        );

        // Step 2: the frame's declared subjects are read straight off the
        // operation's own effect, unchanged from the domain package --
        // never re-derived from `anchor`/`frame` or any node search.
        let declared = frame.operation().declaration().effect();
        assert_eq!(declared.modifies, vec![modifies_decl.clone()]);
        assert_eq!(declared.creates, vec![creates_decl.clone()]);
        assert!(declared.deletes.is_empty());

        // Step 3: the frame's own anchor node resolves to its
        // DeclarationKey only by reading the recorded correspondence.
        let mut correspondence = model_correspondence();
        assert_eq!(
            record_correspondence(
                &mut correspondence,
                frame.anchor().clone(),
                context_decl.clone()
            ),
            Ok(())
        );
        assert_eq!(correspondence.resolve(&frame.anchor()), Some(&context_decl));

        // Step 4 (adverse): a correspondence rebuilt without that entry
        // (simulating a stale/incomplete correspondence) resolves the same
        // node to `None`; `resolve` has no other source to fall back to.
        let stale = model_correspondence();
        assert_eq!(stale.resolve(&frame.anchor()), None);

        // Step 5: a freshly rebuilt correspondence with the entry
        // reproduces exactly step 3's resolution.
        let mut rebuilt = model_correspondence();
        assert_eq!(
            record_correspondence(&mut rebuilt, frame.anchor().clone(), context_decl.clone()),
            Ok(())
        );
        assert_eq!(rebuilt.resolve(&frame.anchor()), Some(&context_decl));
    }
}
