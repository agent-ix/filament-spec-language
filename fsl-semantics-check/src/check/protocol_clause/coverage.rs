// SPDX-License-Identifier: AGPL-3.0-or-later
//! The part of a protocol's content [`check`](super::check) does not read:
//! which constructs are not yet checked, and the grammar's required
//! `using`, role and binder-type resolution.

use std::collections::BTreeMap;

use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin,
};
use filament_semantic_value::protocol::ProtocolNodeKind;
use fsl_forms::{ProtocolConstructKind, ProtocolDeclarationForm};
use fsl_foundation::Span;

use super::refusal;
use crate::check::profile::protocol_profile;
use crate::check::refusal::{AliasKind, ProtocolAnchorCause, SemanticCheckRefusal};
use crate::check::Scope;
use crate::value::layer::HeaderLayer;
use filament_checked::model::temporal::TemporalProfile;
use fsl_foundation::selection::AuthoredProfileSelection;
use ix_trace_rs::implements;

/// Whether this checker covers a static node of `kind`: every node kind of
/// the `run` tree is checked (`graph`, `protocol_controls`, `protocol_slots`,
/// `protocol_obligation`, `protocol_memory`). Exhaustive, so a new node kind
/// must be classified here.
fn covered_kind(kind: ProtocolNodeKind) -> bool {
    use ProtocolNodeKind as K;
    match kind {
        K::Sequence
        | K::Parallel
        | K::Branch
        | K::Attempt
        | K::Finish
        | K::CompensateTemplate
        | K::Send
        | K::Receive
        | K::Effect
        | K::Event
        | K::Commit
        | K::Choice
        | K::Repeat
        | K::Case
        | K::Await
        | K::Check
        | K::Fence => true,
    }
}

/// Whether a protocol construct of `kind` is checked: a protocol-level
/// `capture` and an `activation on each` are (FR-381, `protocol_obligation`),
/// a `channel` with its `fifo` key is (FR-218, `protocol_controls`), a
/// `terminal when` predicate is (FR-211, `protocol_slots`), a `requires
/// temporal` requirement is (FR-218, `protocol_requirement`), a
/// `relationship` is (FR-218, `protocol_relationship`), and a `related by`
/// clause and a replicated role are (FR-218, `protocol_slots`). Exhaustive, so a new construct kind
/// must be classified here.
fn covered_construct(kind: ProtocolConstructKind) -> bool {
    use ProtocolConstructKind as K;
    match kind {
        K::Capture
        | K::ActivationEach
        | K::Channel
        | K::FifoOrdering
        | K::TerminalWhen
        | K::Requirement
        | K::Relationship
        | K::Related
        | K::ReplicatedRole => true,
        K::JoinPredicate => true,
    }
}

/// The rest of a protocol's content, once
/// [`check`](super::check) has resolved its anchors, binders and attempt
/// bindings and compiled its control tree.
///
/// Every node kind and expression slot of the `run` tree is checked
/// (`graph`, `protocol_controls`, `protocol_slots`, `protocol_obligation`,
/// `protocol_memory`).
/// A protocol holding a node kind [`covered_kind`] rejects or
/// a [`fsl_forms::ProtocolConstructKind`] that no checker reads yet
/// ([`covered_construct`] says which are checked) refuses
/// `unsupported_construct`/`not-yet-implemented` once, at the earliest such
/// construct, rather than compiling with unchecked content that the emitted
/// package then silently omits (SR-753 FND-002, SR-761 FND-001).
///
/// A protocol made only of covered parts still has content the grammar
/// requires of every protocol, which is checked here: its `using` alias,
/// and each `check`'s and `await`'s, names a profile selection; each role's
/// object type resolves and no two roles share a name; each attempt's,
/// event's and commit's `by`, and each `choice`'s and `repeat`'s owner,
/// names a declared role; and each binder's declared type resolves against
/// the package `scope`. Refusals are in source position order.
#[implements("FR-218-AC-24")]
pub(crate) fn content(
    protocol: &ProtocolDeclarationForm,
    alias_names: &BTreeMap<String, AliasKind>,
    scope: &Scope,
    models: &[crate::check::lowering::AdmittedModel],
    exact: crate::check::exact_ops::Exact<'_>,
) -> Vec<SemanticCheckRefusal> {
    let refusal = |cause| {
        let mut found = super::refusal(cause);
        found.location = Location::root(Origin::TypeDeclaration {
            name: protocol.name.name.clone(),
        });
        found
    };
    let uncovered = protocol
        .declarations
        .iter()
        .filter(|declaration| !covered_kind(declaration.kind))
        .map(|declaration| (declaration.name.span, declaration.kind.label()))
        .chain(
            protocol
                .constructs
                .iter()
                .filter(|construct| !covered_construct(construct.kind))
                .map(|construct| (construct.span, construct.kind.label())),
        )
        .min_by_key(|(span, _)| span.start);
    if let Some((span, construct)) = uncovered {
        return vec![refusal(ProtocolAnchorCause::Unimplemented {
            name: protocol.name.name.clone(),
            construct,
            span,
        })];
    }

    let mut refusals: Vec<(Span, SemanticCheckRefusal)> = Vec::new();
    let mut roles: BTreeMap<&str, Vec<Span>> = BTreeMap::new();
    let types = scope.for_declaration(&protocol.name.name, exact);
    for role in &protocol.roles {
        roles
            .entry(role.name.name.as_str())
            .or_default()
            .push(role.name.span);
        let whole_model = alias_names.get(&role.context.name) == Some(&AliasKind::Model)
            && types.model_selection(&role.context.name).is_some();
        if !whole_model
            && types.object_type_named(&role.context.name).is_none()
            && types.named_types(&role.context.name).is_empty()
            && types.model_port(&role.context.name).is_none()
        {
            let model = role
                .context
                .name
                .split_once("::")
                .and_then(|(alias, member)| {
                    Some((
                        scope.declared_model(models, &protocol.name.name, alias)?,
                        member,
                    ))
                });
            let declared = match model {
                Some((model, member)) => match model.export_candidates(member, exact) {
                    Ok(candidates) => !candidates.is_empty(),
                    Err(stop) => {
                        let location = Location::root(Origin::TypeDeclaration {
                            name: protocol.name.name.clone(),
                        });
                        return vec![crate::check::stage_exec::stop_refusal(&location, &stop)];
                    }
                },
                None => false,
            };
            refusals.push((
                role.context.span,
                refusal(if declared {
                    ProtocolAnchorCause::RoleModel {
                        role: role.name.name.clone(),
                        context: role.context.name.clone(),
                        span: role.context.span,
                    }
                } else {
                    ProtocolAnchorCause::MissingRoleType {
                        role: role.name.name.clone(),
                        context: role.context.name.clone(),
                        span: role.context.span,
                    }
                }),
            ));
        }
    }
    for (name, loci) in &roles {
        if loci.len() < 2 {
            continue;
        }
        for &span in loci {
            refusals.push((
                span,
                refusal(ProtocolAnchorCause::Ambiguous {
                    name: (*name).to_owned(),
                    loci: loci.clone(),
                    span,
                }),
            ));
        }
    }
    for attempt in &protocol.attempts {
        if !roles.contains_key(attempt.role.name.as_str()) {
            refusals.push((
                attempt.role.span,
                refusal(ProtocolAnchorCause::MissingRole {
                    role: attempt.role.name.clone(),
                    span: attempt.role.span,
                }),
            ));
        }
    }
    // FR-218: an `event` or `commit` written `by`, and a `choice` or
    // `repeat` owned `by`, a role the protocol declares.
    let owners = protocol
        .declarations
        .iter()
        .filter(|declaration| declaration.kind != ProtocolNodeKind::Attempt)
        .filter_map(|declaration| Some((&declaration.name.name, declaration.role.as_ref()?)))
        .chain(
            protocol
                .choices
                .iter()
                .map(|choice| (&choice.name.name, &choice.owner)),
        )
        .chain(
            protocol
                .repeats
                .iter()
                .map(|repeat| (&repeat.name.name, &repeat.owner)),
        );
    for (node, owner) in owners {
        if !roles.contains_key(owner.name.as_str()) {
            refusals.push((
                owner.span,
                refusal(ProtocolAnchorCause::NodeRole {
                    node: node.clone(),
                    name: owner.name.clone(),
                    span: owner.span,
                }),
            ));
        }
    }
    for binder in &protocol.binders {
        if let Err(error) = crate::check::type_form::resolve_form(&types, &binder.value_type) {
            refusals.push((
                error.span,
                refusal(ProtocolAnchorCause::BinderType {
                    binder: binder.name.name.clone(),
                    fault: error.fault,
                    span: error.span,
                }),
            ));
        }
    }
    refusals.sort_by_key(|(span, _)| span.start);
    refusals.into_iter().map(|(_, refusal)| refusal).collect()
}

/// Checks every profile alias declared at a protocol use site against that
/// site's closed profile family, retaining refusal spans for source ordering.
pub(crate) fn profile_uses(
    protocol: &ProtocolDeclarationForm,
    alias_names: &BTreeMap<String, AliasKind>,
    profiles: &[AuthoredProfileSelection],
) -> Vec<(Span, SemanticCheckRefusal)> {
    let mut refusals = Vec::new();
    let mut add = |using: &fsl_forms::UsingAlias, required, admits| {
        if let Some(refusal) = validate_profile_use(using, required, profiles, alias_names, admits)
        {
            refusals.push(refusal);
        }
    };
    add(&protocol.using, "protocol profile", admits_protocol_profile);
    for check in &protocol.checks {
        add(&check.using, "state-bearing layer", admits_state_layer);
    }
    for await_form in &protocol.awaits {
        add(&await_form.using, "temporal profile", admits_timed_profile);
    }
    for compensation in &protocol.compensations {
        add(
            &compensation.using,
            "temporal profile",
            admits_timed_profile,
        );
    }
    refusals.sort_by_key(|(span, _)| span.start);
    refusals
}

fn validate_profile_use(
    using: &fsl_forms::UsingAlias,
    required: &'static str,
    profiles: &[AuthoredProfileSelection],
    alias_names: &BTreeMap<String, AliasKind>,
    admits: fn(&str) -> bool,
) -> Option<(Span, SemanticCheckRefusal)> {
    let Some(selection) = profiles
        .iter()
        .find(|profile| profile.selection.alias == using.alias)
    else {
        if alias_names.get(&using.alias) != Some(&AliasKind::Profile) {
            return Some((
                using.span,
                refusal(ProtocolAnchorCause::MissingProfile {
                    alias: using.alias.clone(),
                    span: using.span,
                }),
            ));
        }
        return None;
    };
    if !admits(&selection.selection.identity) {
        return Some((
            using.span,
            refusal(ProtocolAnchorCause::WrongProfileKind {
                alias: using.alias.clone(),
                selected: selection.selection.identity.clone(),
                required,
                span: using.span,
            }),
        ));
    }
    None
}

fn admits_protocol_profile(identity: &str) -> bool {
    protocol_profile(identity).is_some()
}

fn admits_timed_profile(identity: &str) -> bool {
    crate::check::temporal_profile_from_identity(identity)
        .is_some_and(|profile| profile != TemporalProfile::InfiniteTrace)
}

fn admits_state_layer(identity: &str) -> bool {
    HeaderLayer::from_identity(identity).is_some()
}
