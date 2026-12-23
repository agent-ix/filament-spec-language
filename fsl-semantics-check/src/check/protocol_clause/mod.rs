// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-113: the `ProtocolClause` family's S3 scope check over one protocol's
//! `ScopedAnchorForm`s (ADR-012 §12.2 Check row).
//!
//! Each anchor's first segment resolves in the innermost scope of its
//! `scope`, then in each enclosing scope outward, then at the top level; a
//! later segment resolves among the names its previous target declares
//! directly. A scope that declares two static nodes of one name refuses
//! `ambiguous_declaration`/`ambiguous-name` at each declaration, and an
//! anchor whose resolution decides on that name refuses the same way at the
//! anchor. A resolved anchor is checked against the admitted target kinds
//! of its site (FR-113 "Behavior" table); a mismatch refuses
//! `ill_typed`/`type-mismatch`, naming the site, the admitted kinds and the
//! actual kind. A `receive` whose channel disagrees with the `send` its
//! `receive-of` anchor names refuses the same way, naming both channels.
//!
//! FR-113's binder no-shadowing rule (a record binder, a capture, a
//! compensation trigger or a retry or recovery parameter shadowing a
//! model/profile alias, a native declaration of the package or another
//! active local binder) is checked here too, over the `BinderForm`s the S2
//! extension builds for every binder position. Binder reuse is refused only
//! when the earlier binder's scope remains active at the later declaration;
//! a completed child scope or disjoint sibling scope does not collide. The
//! finish and compensation-template record binders are associated with
//! their owning declaration because their local extent is not a named
//! control scope. Package aliases and native declarations remain
//! package-wide. Only the shadowing binder refuses, naming the active
//! binder or package declaration it conflicts with.

mod anchors;
mod attempts;
mod awaits;
mod binders;
mod coverage;
mod graph;
mod types;

#[cfg(all(test, not(feature = "test-heavy")))]
mod tests;

use crate::check::Edge;
pub(super) use awaits::Selections;
pub(super) use coverage::{content, profile_uses};
use filament_checked::construct;
use filament_checked::model::protocol::{
    CheckedControlTree, CheckedJoinPolicy, CheckedOutstanding, CheckedOwner, ProtocolNodeId,
};
pub(crate) use graph::{dominates, repeat_body};
pub(crate) use types::BoundAttempt;
use types::PendingPredicateJoin;
pub(crate) use types::ProtocolDraft;

use std::collections::{BTreeMap, BTreeSet};

use fsl_forms::{BinderForm, BinderKind, JoinPolicy, ProtocolDeclarationForm};
use fsl_foundation::Span;

use super::protocol_requirement::UnitDeclarations;
use super::refusal::{AliasKind, CheckCause, ProtocolAnchorCause, SemanticCheckRefusal};
use super::state_clause::{AttemptDeclaration, StateClauseDeclaration};
use super::{Scope, Signatures};
use anchors::{check_kind, resolve, scope_key, ScopeKey};
use attempts::bind_attempts;
use binders::shadow_refusals;
use filament_semantic_value::location::ExpressionOwner as Origin;

fn refusal(cause: ProtocolAnchorCause) -> SemanticCheckRefusal {
    SemanticCheckRefusal {
        // A protocol has no expression tree for a `Location` path to walk;
        // `region::DeclarationRegions::refusal_region` reads a
        // `ProtocolAnchor` cause's own span directly instead, so this
        // `Location` is never resolved.
        location: filament_semantic_value::location::ExpressionLocation::root(Origin::Expression),
        cause: Box::new(CheckCause::ProtocolAnchor(Edge::new(cause))),
    }
}

/// FR-113: the protocol node `protocol`'s scoped anchors resolve to, and
/// FR-114: each `attempt`'s own `contracts` list checked against its
/// already-resolved operation -- or the refusals below, in source
/// position order (declaration-order duplicate refusals first at equal
/// span, then binder-shadow refusals, then per-anchor refusals, then
/// per-contract refusals). `alias_names` (the unit's own `profile`/`model`
/// selection aliases), `native_names` (its `dimension` and `unit`
/// declaration names), `scope` (the package's other native type
/// declarations: `type`, `record`, `tuple` and `enum`) and `signatures`
/// (its native function declarations) are the only package-wide state this
/// checker reads, for FR-113 "Refusals" binder no-shadowing rule;
/// `attempts` (the assembler's own per-attempt operation resolution) and
/// `state_clauses` (the unit's own checked state clauses, for FR-114's
/// `contracts` check) are read for FR-114 alone; every other check is over
/// the protocol's own form. Once every anchor resolves, the `run` control
/// tree and its compiled causal edge relation are built (FR-218), and a
/// cycle without the `repeat` back edges, or a `repeat` whose body does not
/// necessarily step, is refused. Each `await` is checked too: its awaited
/// event's form, its `within` window and the unit's `temporal_profile`
/// selection (`selections`; the protocol profile's identity is what the
/// awaited-form and progress refusals name). Returns the checked
/// protocol (its `attempts` empty: S4/lowering fills it in) alongside the
/// S3-level `BoundAttempt`s `check::mod`'s own pipeline lowers next.
#[allow(clippy::too_many_arguments)] // each input is a distinct package table the check reads
pub(super) fn check(
    protocol: &ProtocolDeclarationForm,
    alias_names: &BTreeMap<String, AliasKind>,
    native_names: &BTreeSet<String>,
    scope: &Scope,
    signatures: &Signatures,
    declarations: &UnitDeclarations<'_>,
    attempts: &[AttemptDeclaration],
    state_clauses: &[StateClauseDeclaration],
    selections: Selections<'_>,
    exact: crate::check::exact_ops::Exact<'_>,
) -> Result<(ProtocolDraft, Vec<BoundAttempt>), Vec<SemanticCheckRefusal>> {
    let mut refusals: Vec<(Span, SemanticCheckRefusal)> = Vec::new();

    // Every static node by (its scope, its name): the declaration
    // collection FR-113 Inputs asks S2 for. A scope with two or more
    // entries of one name is refused up front, independent of whether any
    // anchor names it (FR-113 "Refusals").
    let mut by_scope_name: BTreeMap<(ScopeKey, String), Vec<usize>> = BTreeMap::new();
    for (index, declaration) in protocol.declarations.iter().enumerate() {
        by_scope_name
            .entry((
                scope_key(protocol, declaration.scope),
                declaration.name.name.clone(),
            ))
            .or_default()
            .push(index);
    }
    for ((_, name), indices) in &by_scope_name {
        if indices.len() < 2 {
            continue;
        }
        let loci: Vec<Span> = indices
            .iter()
            .map(|&index| protocol.declarations[index].name.span)
            .collect();
        for &index in indices {
            let span = protocol.declarations[index].name.span;
            refusals.push((
                span,
                refusal(ProtocolAnchorCause::Ambiguous {
                    name: name.clone(),
                    loci: loci.clone(),
                    span,
                }),
            ));
        }
    }

    refusals.extend(shadow_refusals(
        protocol,
        alias_names,
        native_names,
        scope,
        signatures,
        exact,
    ));
    refusals.extend(
        check_predicate_joins(protocol, signatures, declarations, exact).map_err(|stop| {
            vec![crate::check::stage_exec::stop_refusal(
                &filament_semantic_value::location::ExpressionLocation::root(
                    Origin::TypeDeclaration {
                        name: protocol.name.name.clone(),
                    },
                ),
                &stop,
            )]
        })?,
    );

    let mut resolved = Vec::with_capacity(protocol.scoped_anchors.len());
    for anchor in &protocol.scoped_anchors {
        match resolve(protocol, &by_scope_name, anchor) {
            Ok(target) => {
                if let Some(cause) = check_kind(protocol, anchor, target) {
                    refusals.push((anchor.anchor.span, refusal(cause)));
                } else {
                    resolved.push(target);
                }
            }
            Err(cause) => refusals.push((anchor.anchor.span, refusal(cause))),
        }
    }

    let (bound_attempts, contract_refusals) =
        bind_attempts(protocol, attempts, state_clauses, scope.types(), exact).map_err(|stop| {
            vec![crate::check::stage_exec::stop_refusal(
                &filament_semantic_value::location::ExpressionLocation::root(
                    Origin::TypeDeclaration {
                        name: protocol.name.name.clone(),
                    },
                ),
                &stop,
            )]
        })?;
    refusals.extend(contract_refusals);

    let (awaits, await_spans) = match awaits::check(protocol, selections) {
        Ok(awaits) => awaits,
        Err(await_refusals) => {
            refusals.extend(await_refusals);
            (Vec::new(), Vec::new())
        }
    };

    let compiled = if refusals.is_empty() {
        match graph::compile(protocol, &resolved, selections.protocol) {
            Ok(compiled) => Some(compiled),
            Err(graph_refusals) => {
                refusals.extend(graph_refusals);
                None
            }
        }
    } else {
        None
    };

    if let Some(compiled) = &compiled {
        refusals.extend(observe_only_refusals(protocol, &resolved, &compiled.tree));
    }

    let Some(compiled) = compiled.filter(|_| refusals.is_empty()) else {
        // FR-113 "Outputs": refusals in source position order. `sort_by_key`
        // is stable, so refusals at equal spans (the up-front duplicate
        // pass, which emits one per declaration at that declaration's own
        // span) keep their relative order.
        refusals.sort_by_key(|(span, _)| span.start);
        return Err(refusals.into_iter().map(|(_, refusal)| refusal).collect());
    };

    let unit = scope.for_declaration(&protocol.name.name, exact);
    let roles = protocol
        .roles
        .iter()
        .map(|role| {
            let port = unit.model_port(&role.context.name);
            let alias = role
                .context
                .name
                .split_once("::")
                .map_or(role.context.name.as_str(), |(alias, _)| alias);
            construct::checked_role(
                role.name.name.clone(),
                port.map(|(_, owner)| owner.clone())
                    .or_else(|| unit.object_type_named(&role.context.name)),
                port.map(|(key, _)| key.clone()),
                // Only a Port role is written `on M::X` and binds the
                // model's selection; every other role keeps the whole-name
                // lookup, so a qualified non-Port role gets no selection.
                unit.model_selection(if port.is_some() {
                    alias
                } else {
                    role.context.name.as_str()
                })
                .map(|selection| selection.identity.clone()),
                role.replicated.is_some(),
                role.observe_only,
            )
        })
        .collect();
    let mut parallels = Vec::new();
    let mut pending_predicate_joins = Vec::new();
    for parallel in &protocol.parallels {
        let mut joined: Vec<String> = Vec::new();
        for label in &parallel.labels {
            if !joined.contains(&label.name) {
                joined.push(label.name.clone());
            }
        }
        let node = ProtocolNodeId::new(parallel.declaration);
        let outstanding = parallel.outstanding.as_ref().map(|rule| match rule.value {
            fsl_forms::Outstanding::Continue => CheckedOutstanding::Continue,
            fsl_forms::Outstanding::Cancel => CheckedOutstanding::Cancel,
        });
        let policy = match &parallel.join.value {
            fsl_forms::JoinPolicy::All => Some(CheckedJoinPolicy::All),
            fsl_forms::JoinPolicy::Any => Some(CheckedJoinPolicy::Any),
            fsl_forms::JoinPolicy::Quorum(count) => Some(CheckedJoinPolicy::Quorum(*count)),
            fsl_forms::JoinPolicy::Predicate(name) => {
                // `check_predicate_joins` refused a name that is no
                // function signature.
                let Some(function) = signatures.position(name) else {
                    continue;
                };
                pending_predicate_joins.push(PendingPredicateJoin {
                    node,
                    function,
                    name: name.clone(),
                    joined: joined.clone(),
                    outstanding,
                });
                None
            }
        };
        if let Some(policy) = policy {
            parallels.push(construct::checked_parallel(
                ProtocolNodeId::new(parallel.declaration),
                policy,
                joined,
                outstanding,
            ));
        }
    }

    let finish = protocol
        .declarations
        .iter()
        .enumerate()
        .find(|(_, declaration)| {
            declaration.kind == filament_semantic_value::protocol::ProtocolNodeKind::Finish
        })
        .map(|(index, declaration)| (ProtocolNodeId::new(index), declaration.name.name.clone()));

    let vias = protocol
        .declarations
        .iter()
        .enumerate()
        .filter_map(|(index, declaration)| {
            declaration.channel.as_ref().map(|channel| {
                construct::checked_via(ProtocolNodeId::new(index), channel.name.clone())
            })
        })
        .collect();

    Ok((
        ProtocolDraft {
            name: protocol.name.name.clone(),
            vias,
            owners: Vec::new(),
            roles,
            parallels,
            pending_predicate_joins,
            node: None,
            terminal_node: None,
            finish,
            resolved_anchors: resolved,
            attempts: Vec::new(),
            recommendations: Vec::new(),
            obligations: Default::default(),
            compensation_spans: Vec::new(),
            obligation_units: Default::default(),
            channels: Vec::new(),
            channel_spans: Vec::new(),
            controls: compiled.tree,
            edges: compiled.edges,
            slots: Default::default(),
            compensation_operations: Vec::new(),
            awaits,
            await_spans,
            requirements: Vec::new(),
            requirement_sites: Vec::new(),
            relationships: Vec::new(),
            relationship_spans: Vec::new(),
            memory: Default::default(),
        },
        bound_attempts,
    ))
}

/// FR-218: refuse each state-changing action held by an observe-only control
/// or performed by an observe-only role, at the action's full declaration.
fn observe_only_refusals(
    protocol: &ProtocolDeclarationForm,
    resolved: &[ProtocolNodeId],
    controls: &CheckedControlTree,
) -> Vec<(Span, SemanticCheckRefusal)> {
    use filament_semantic_value::protocol::ProtocolNodeKind as K;
    use fsl_forms::AnchorSite;

    let observed_roles: BTreeSet<&str> = protocol
        .roles
        .iter()
        .filter(|role| role.observe_only)
        .map(|role| role.name.name.as_str())
        .collect();
    let channel_from = |name: &str| {
        protocol
            .channels
            .iter()
            .find(|channel| channel.name.name == name)
            .map(|channel| channel.from.name.as_str())
    };
    let mut refusals = Vec::new();

    for (index, declaration) in protocol.declarations.iter().enumerate() {
        let action = match declaration.kind {
            K::Attempt => Some((
                "attempt",
                declaration.role.as_ref().map(|role| role.name.as_str()),
            )),
            K::Effect => {
                let role = protocol
                    .scoped_anchors
                    .iter()
                    .enumerate()
                    .find(|(_, anchor)| {
                        anchor.owner == index && anchor.site == AnchorSite::EffectOf
                    })
                    .and_then(|(anchor_index, _)| resolved.get(anchor_index))
                    .and_then(|target| protocol.declarations.get(target.index()))
                    .and_then(|target| target.role.as_ref())
                    .map(|role| role.name.as_str());
                Some(("effect", role))
            }
            K::Send => Some((
                "send",
                declaration
                    .channel
                    .as_ref()
                    .and_then(|channel| channel_from(&channel.name)),
            )),
            K::Commit => Some((
                "commit",
                declaration.role.as_ref().map(|role| role.name.as_str()),
            )),
            K::Event
                if protocol
                    .scoped_anchors
                    .iter()
                    .any(|anchor| anchor.owner == index && anchor.site == AnchorSite::EventFor) =>
            {
                Some((
                    "event-for",
                    declaration.role.as_ref().map(|role| role.name.as_str()),
                ))
            }
            K::CompensateTemplate => protocol
                .compensations
                .iter()
                .find(|template| template.name.name == declaration.name.name)
                .map(|template| ("compensate", Some(template.role.name.as_str()))),
            _ => None,
        };
        let Some((action, role)) = action else {
            continue;
        };

        let scope: Vec<&str> = protocol
            .scope_names(declaration.scope)
            .into_iter()
            .map(|name| name.name.as_str())
            .collect();
        let control_boundary = controls
            .controls()
            .iter()
            .filter(|control| {
                control.observe_only()
                    && control.path().len() <= scope.len()
                    && control
                        .path()
                        .iter()
                        .map(String::as_str)
                        .eq(scope[..control.path().len()].iter().copied())
            })
            .max_by_key(|control| control.path().len())
            .map(|control| control.name().to_owned());
        let boundary = control_boundary
            .or_else(|| {
                declaration
                    .observe_only
                    .then(|| declaration.name.name.clone())
            })
            .or_else(|| {
                role.filter(|role| observed_roles.contains(role))
                    .map(str::to_owned)
            });
        let Some(boundary) = boundary else {
            continue;
        };
        let span = declaration.span;
        refusals.push((
            span,
            refusal(ProtocolAnchorCause::ObserveOnlyAction {
                action,
                boundary,
                span,
            }),
        ));
    }
    refusals
}

/// FR-218: validate repeat-body progress after the slot checker has proved
/// nested repeat exit feasibility under the shared S3 work meter.
pub(crate) fn progress(
    protocol: &ProtocolDeclarationForm,
    checked: &ProtocolDraft,
    profile: Option<&str>,
    nested_false_feasible: &BTreeMap<ProtocolNodeId, bool>,
) -> Vec<(Span, SemanticCheckRefusal)> {
    graph::progress(protocol, &checked.controls, profile, nested_false_feasible)
}

/// FR-218: resolve and type-check every predicate join's named function.
fn check_predicate_joins(
    protocol: &ProtocolDeclarationForm,
    signatures: &Signatures,
    declarations: &UnitDeclarations<'_>,
    exact: crate::check::exact_ops::Exact<'_>,
) -> Result<Vec<(Span, SemanticCheckRefusal)>, filament_exact::Stop> {
    let mut refusals = Vec::new();
    for parallel in &protocol.parallels {
        let JoinPolicy::Predicate(function) = &parallel.join.value else {
            continue;
        };
        let span = parallel.predicate_span.unwrap_or(parallel.join.span);
        let Some(kind) = declarations.kind(function) else {
            refusals.push((
                span,
                refusal(ProtocolAnchorCause::JoinFunctionMissing {
                    parallel: parallel.name.name.clone(),
                    function: function.clone(),
                    span,
                }),
            ));
            continue;
        };
        if declarations.callable_kind(function) != Some(fsl_forms::DeclarationKind::Function) {
            refusals.push((
                span,
                refusal(ProtocolAnchorCause::JoinFunctionKind {
                    parallel: parallel.name.name.clone(),
                    function: function.clone(),
                    kind,
                    span,
                }),
            ));
            continue;
        }
        let Some(index) = signatures.position(function) else {
            refusals.push((
                span,
                refusal(ProtocolAnchorCause::JoinFunctionMissing {
                    parallel: parallel.name.name.clone(),
                    function: function.clone(),
                    span,
                }),
            ));
            continue;
        };
        let Some(signature) = signatures.as_slice().get(index) else {
            continue;
        };
        let distinct_labels: BTreeSet<&str> = parallel
            .labels
            .iter()
            .map(|label| label.name.as_str())
            .collect();
        let joins = signature.parameters.len() == distinct_labels.len()
            && signature
                .parameters
                .iter()
                .all(|(_, value_type)| *value_type == filament_exact::ValueType::Boolean)
            && signature.result == filament_exact::ValueType::Boolean;
        if !joins {
            let actual_parameters = signature
                .parameters
                .iter()
                .map(|(_, value_type)| value_type.checked_copy(exact.bounds(), exact.storage()))
                .collect::<Result<Vec<_>, _>>()?;
            let expected_parameters = (0..distinct_labels.len())
                .map(|_| filament_exact::ValueType::Boolean)
                .collect::<Vec<_>>();
            refusals.push((
                span,
                refusal(ProtocolAnchorCause::JoinFunctionType {
                    parallel: parallel.name.name.clone(),
                    function: function.clone(),
                    expected_parameters: expected_parameters.into_boxed_slice(),
                    actual_parameters: actual_parameters.into_boxed_slice(),
                    expected_result: Box::new(filament_exact::ValueType::Boolean),
                    actual_result: Box::new(
                        signature
                            .result
                            .checked_copy(exact.bounds(), exact.storage())?,
                    ),
                    span,
                }),
            ));
        }
    }
    Ok(refusals)
}

/// The name of the role that owns the node `declaration` as written
/// (ADR-027 RR-2): the role of an `attempt` or `event` written `by`, a
/// `send`'s channel's `from` role, a `receive`'s channel's `to` role. `None`
/// for any other node, or a channel that is declared nowhere.
pub(crate) fn written_owner(
    protocol: &ProtocolDeclarationForm,
    declaration: usize,
) -> Option<&str> {
    let node = protocol.declarations.get(declaration)?;
    let channel = |to: bool| {
        let name = &node.channel.as_ref()?.name;
        let channel = protocol
            .channels
            .iter()
            .find(|candidate| &candidate.name.name == name)?;
        Some(if to { &channel.to } else { &channel.from }.name.as_str())
    };
    match node.kind {
        filament_semantic_value::protocol::ProtocolNodeKind::Attempt
        | filament_semantic_value::protocol::ProtocolNodeKind::Event => {
            node.role.as_ref().map(|role| role.name.as_str())
        }
        filament_semantic_value::protocol::ProtocolNodeKind::Send => channel(false),
        filament_semantic_value::protocol::ProtocolNodeKind::Receive => channel(true),
        _ => None,
    }
}

/// The role that owns each node a role acts at (ADR-027 RR-2, RR-4): an
/// `attempt` or `event` written `by` it, a `send` by its channel's `from`
/// role, a `receive` by its channel's `to` role, and a `choice` or `repeat`
/// by its `by` owner. A role or channel name that resolves to no declared
/// one owns nothing; the controls check refuses it.
pub(crate) fn owners(
    protocol: &ProtocolDeclarationForm,
    checked: &ProtocolDraft,
) -> Vec<CheckedOwner> {
    let role_of = |name: &str| checked.roles.iter().position(|role| role.name() == name);
    let mut owners = Vec::new();
    for index in 0..protocol.declarations.len() {
        if let Some(role) = written_owner(protocol, index).and_then(role_of) {
            owners.push(construct::checked_owner(ProtocolNodeId::new(index), role));
        }
    }
    let decided = protocol
        .choices
        .iter()
        .map(|choice| (choice.declaration, &choice.owner))
        .chain(
            protocol
                .repeats
                .iter()
                .map(|repeat| (repeat.declaration, &repeat.owner)),
        );
    for (declaration, owner) in decided {
        if let Some(role) = role_of(&owner.name) {
            owners.push(construct::checked_owner(
                ProtocolNodeId::new(declaration),
                role,
            ));
        }
    }
    owners.sort_by_key(|owner| owner.node());
    owners
}

/// The `as (x: T)` record binder of the node `declaration` declares: the
/// first record binder written after the node's name. Every node that has
/// one writes it before any other binder.
pub(crate) fn record_binder(
    protocol: &ProtocolDeclarationForm,
    declaration: usize,
) -> Option<&BinderForm> {
    let declaration = protocol.declarations.get(declaration)?;
    protocol
        .binders
        .iter()
        .filter(|binder| {
            binder.kind == BinderKind::RecordBinder
                && binder.name.span.start >= declaration.name.span.end
        })
        .min_by_key(|binder| binder.name.span.start)
}
