// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-218: the S3 checks of a protocol's channels and of its `parallel`
//! joins and `terminal` and `scheduling` members, over the S2 forms of
//! FR-308 (ADR-012 §12.2 Check row).
//!
//! A channel declares its two roles, its payload type, its ordering, its
//! delivery policy, its capacity and its overflow policy. Each premise is a
//! separate fact: this check records every one exactly as written and
//! derives none from another, so two channels that differ in exactly one
//! premise, the overflow policy's loss selector included, are different
//! [`CheckedChannel`]s. A `parallel` join must name branches of its own
//! control and must be sound for the branches it lists; a protocol holds at
//! most one `terminal` and one `scheduling` member.
//!
//! Each `send` and `receive` names a declared channel and binds its
//! `carries` type. A `fifo` key is checked through the one clause checker
//! (FR-104) over its binder and constants only: it reads no model state and
//! its type admits `=`. A `predicate(name)` join resolves a pure function
//! whose parameters match the distinct branch labels and records its checked
//! function identity.

use crate::check::Edge;
use std::collections::{BTreeMap, BTreeSet, HashMap};

use filament_exact::{Stop, ValueType};
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin,
};
use filament_semantic_value::protocol::ChannelDelivery;
use fsl_forms::{
    BinaryOperator, BinderKind, ChannelForm, ChannelOrdering, Expression, ExpressionForm,
    JoinPolicy, ParallelForm, ParameterForm, ProtocolDeclarationForm, ProtocolMemberForm,
    TypeFormHead,
};
use fsl_foundation::Span;

use super::exact_ops::Exact;
use super::lookup::{step, RecordBinders};
use super::lowering::{protocol_location, ProtocolSite};
use super::protocol_obligation::{model_state_reads, span_of, type_body, wraps, Goal};
use super::refusal::{
    AliasKind, ChannelEnd, CheckCause, JoinFault, ProtocolAnchorCause, SemanticCheckRefusal,
};
use super::state_clause::ClauseDeclarations;
use super::type_form::resolve_form;
use super::Scope;
use crate::family::CheckContext;
use filament_checked::construct;
use filament_checked::model::protocol::{
    CheckedChannel, CheckedOrdering, CheckedRelationship, CheckedRole, ConnectionDirection,
};
use filament_checked::CheckedBody;

/// `value_type` copied under `exact`; a stop is recorded at `span` as the
/// observed cause and `None` returned.
fn copied(
    value_type: &ValueType,
    exact: Exact<'_>,
    span: Span,
    refusals: &mut Vec<(Span, SemanticCheckRefusal)>,
) -> Option<ValueType> {
    match value_type.checked_copy(exact.bounds(), exact.storage()) {
        Ok(copy) => Some(copy),
        Err(stop) => {
            stopped(&stop, span, refusals);
            None
        }
    }
}

/// Record the kernel `stop` at `span` as the observed cause.
fn stopped(stop: &Stop, span: Span, refusals: &mut Vec<(Span, SemanticCheckRefusal)>) {
    let location = Location::root(Origin::Expression);
    refusals.push((span, super::stage_exec::stop_refusal(&location, stop)));
}

fn refusal(cause: ProtocolAnchorCause) -> SemanticCheckRefusal {
    SemanticCheckRefusal {
        // A protocol has no expression tree for a `Location` path to walk;
        // `region::DeclarationRegions::refusal_region` reads a
        // `ProtocolAnchor` cause's own span directly instead.
        location: Location::root(Origin::Expression),
        cause: Box::new(CheckCause::ProtocolAnchor(Edge::new(cause))),
    }
}

/// The clause checker's inputs a FIFO key is checked with, and the
/// package's running node total.
struct Keys<'k, 'a, 'c> {
    declarations: &'k ClauseDeclarations<'a>,
    cx: &'k mut CheckContext<'c, Scope>,
    nodes: u64,
    profile: Option<&'k str>,
}

/// FR-218: the channels, joins and `terminal`/`scheduling` members of
/// `protocol`, with the package's running node total after the FIFO keys,
/// or the refusals in source position order. The channels are returned in
/// source order.
#[allow(clippy::too_many_arguments)]
pub(super) fn check(
    protocol: &ProtocolDeclarationForm,
    alias_names: &BTreeMap<String, AliasKind>,
    relationships: &[CheckedRelationship],
    checked_roles: &[CheckedRole],
    models: &[super::lowering::AdmittedModel],
    declarations: &ClauseDeclarations<'_>,
    cx: &mut CheckContext<'_, ClauseDeclarations<'_>>,
    profile: Option<&str>,
) -> Result<(Vec<CheckedChannel>, Vec<Span>, u64), Vec<SemanticCheckRefusal>> {
    let scope = declarations.scope;
    let mut cx = cx.reborrow(scope);
    let mut keys = Keys {
        declarations,
        cx: &mut cx,
        profile,
        nodes: declarations.nodes_used,
    };
    let mut refusals: Vec<(Span, SemanticCheckRefusal)> = Vec::new();
    let roles: BTreeSet<&str> = protocol
        .roles
        .iter()
        .map(|role| role.name.name.as_str())
        .collect();

    for role in &protocol.roles {
        let name = role.context.name.as_str();
        if alias_names.get(name) == Some(&AliasKind::Model) {
            if role.replicated.is_some() {
                refusals.push((
                    role.context.span,
                    refusal(ProtocolAnchorCause::RoleModel {
                        role: role.name.name.clone(),
                        context: role.context.name.clone(),
                        span: role.context.span,
                    }),
                ));
            }
            continue;
        }
        // A name that is no type at all is the missing-type refusal of
        // `protocol_clause::content`.
        let types = scope.for_declaration(&protocol.name.name, keys.exact());
        if types.object_type_named(name).is_none() && !types.named_types(name).is_empty() {
            refusals.push((
                role.context.span,
                refusal(ProtocolAnchorCause::RoleModel {
                    role: role.name.name.clone(),
                    context: role.context.name.clone(),
                    span: role.context.span,
                }),
            ));
        }
    }

    let mut checked = Vec::with_capacity(protocol.channels.len());
    let mut spans = Vec::with_capacity(protocol.channels.len());
    for channel in &protocol.channels {
        if let Some(channel) = check_channel(
            &protocol.name.name,
            channel,
            &roles,
            ChannelModels {
                relationships,
                checked_roles,
                models,
            },
            &mut keys,
            &mut refusals,
        ) {
            spans.push(channel.1);
            checked.push(channel.0);
        }
    }
    refuse_duplicate_channels(&protocol.channels, &mut refusals);
    refuse_fifo_binder_clashes(protocol, &mut refusals);
    check_messages(protocol, scope, keys.exact(), &mut refusals);

    for parallel in &protocol.parallels {
        check_join(protocol, parallel, &mut refusals);
    }
    refuse_repeated_members(protocol, &mut refusals);

    if refusals.is_empty() {
        return Ok((checked, spans, keys.nodes));
    }
    // Source position order; the sort is stable, so refusals at one span
    // keep the order they were found in.
    refusals.sort_by_key(|(span, _)| span.start);
    Err(refusals.into_iter().map(|(_, refusal)| refusal).collect())
}

/// The relationships, checked roles and admitted models a channel's
/// connection is checked against.
#[derive(Clone, Copy)]
struct ChannelModels<'a> {
    relationships: &'a [CheckedRelationship],
    checked_roles: &'a [CheckedRole],
    models: &'a [super::lowering::AdmittedModel],
}

/// One channel's roles and payload type. `None` when any part refuses; the
/// refusals are pushed to `refusals`, the `from` role first.
fn check_channel(
    protocol: &str,
    channel: &ChannelForm,
    roles: &BTreeSet<&str>,
    channel_models: ChannelModels<'_>,
    keys: &mut Keys<'_, '_, '_>,
    refusals: &mut Vec<(Span, SemanticCheckRefusal)>,
) -> Option<(CheckedChannel, Span)> {
    let ChannelModels {
        relationships,
        checked_roles,
        models,
    } = channel_models;
    let scope = keys.declarations.scope;
    let before = refusals.len();
    for (end, role) in [
        (ChannelEnd::From, &channel.from),
        (ChannelEnd::To, &channel.to),
    ] {
        if !roles.contains(role.name.as_str()) {
            refusals.push((
                role.span,
                refusal(ProtocolAnchorCause::ChannelRole {
                    channel: channel.name.name.clone(),
                    end,
                    name: role.name.clone(),
                    span: role.span,
                }),
            ));
        }
    }
    if let ChannelDelivery::Between { lower, upper } = channel.delivery.value {
        if lower > upper {
            refusals.push((
                channel.delivery.span,
                refusal(ProtocolAnchorCause::ChannelDeliveryRange {
                    channel: channel.name.name.clone(),
                    lower,
                    upper,
                    span: channel.delivery.span,
                }),
            ));
        }
    }
    let carries = match resolve_form(&scope.for_declaration(protocol, keys.exact()), &channel.carries) {
        Ok(value @ ValueType::Reference(_)) if channel.via.is_some() => Some(value),
        Ok(ValueType::Reference(_) | ValueType::Population(_)) => {
            let name = match &channel.carries.head {
                TypeFormHead::Name(name) => name.name.clone(),
                TypeFormHead::Builtin(_)
                | TypeFormHead::Collection(_)
                | TypeFormHead::UnitExpression(_)
                | TypeFormHead::Population => String::new(),
            };
            refusals.push((
                channel.carries.span,
                refusal(ProtocolAnchorCause::ChannelCarriesObject {
                    channel: channel.name.name.clone(),
                    name,
                    span: channel.carries.span,
                }),
            ));
            None
        }
        Ok(carries) => Some(carries),
        Err(error) => {
            refusals.push((
                error.span,
                refusal(ProtocolAnchorCause::ChannelType {
                    channel: channel.name.name.clone(),
                    fault: error.fault,
                    span: error.span,
                }),
            ));
            None
        }
    };
    let connection = check_channel_connection(
        protocol,
        channel,
        relationships,
        checked_roles,
        models,
        carries.as_ref(),
        keys.exact(),
        refusals,
    );
    let ordering = match &channel.ordering.value {
        ChannelOrdering::Unordered => Some(CheckedOrdering::Unordered),
        ChannelOrdering::Fifo {
            binder,
            key,
            key_text,
        } => check_fifo(
            protocol,
            channel,
            (binder, key, key_text),
            carries.as_ref(),
            keys,
            refusals,
        ),
    };
    if refusals.len() != before {
        return None;
    }
    Some((
        construct::checked_channel(
            channel.name.name.clone(),
            channel.from.name.clone(),
            channel.to.name.clone(),
            carries?,
            connection,
            ordering?,
            channel.delivery.value,
            channel.capacity.value.clone(),
            channel.overflow.value,
        ),
        channel.span,
    ))
}

/// FR-897: resolve and check the optional connection carried by a channel.
/// The source Port interface types are retained in the relationship facts;
/// conformance is checked against the selected package's admitted model
/// index.
#[allow(clippy::too_many_arguments)]
fn check_channel_connection(
    _protocol: &str,
    channel: &ChannelForm,
    relationships: &[CheckedRelationship],
    roles: &[CheckedRole],
    models: &[super::lowering::AdmittedModel],
    carries: Option<&ValueType>,
    exact: Exact<'_>,
    refusals: &mut Vec<(Span, SemanticCheckRefusal)>,
) -> Option<filament_checked::key::DeclarationKey> {
    let via = channel.via.as_ref()?;
    let Some(relationship) = relationships
        .iter()
        .find(|relationship| relationship.name() == via.name)
    else {
        refusals.push((
            via.span,
            refusal(ProtocolAnchorCause::MissingChannelConnection {
                channel: channel.name.name.clone(),
                name: via.name.clone(),
                span: via.span,
            }),
        ));
        return None;
    };
    let Some(connection) = relationship.connection() else {
        refusals.push((
            via.span,
            refusal(ProtocolAnchorCause::ChannelConnectionExport {
                channel: channel.name.name.clone(),
                name: via.name.clone(),
                required: "connection",
                actual: "relationship",
                export: Box::new(relationship.key().clone()),
                span: via.span,
            }),
        ));
        return None;
    };
    let mut endpoint_role = |name: &str, span: Span| -> Option<&CheckedRole> {
        let role = roles.iter().find(|role| role.name() == name)?;
        if role.model_member().is_none() {
            refusals.push((
                span,
                refusal(ProtocolAnchorCause::ChannelPortRole {
                    channel: channel.name.name.clone(),
                    role: name.to_owned(),
                    span,
                }),
            ));
            return None;
        }
        Some(role)
    };
    let from = endpoint_role(&channel.from.name, channel.from.span)?;
    let to = endpoint_role(&channel.to.name, channel.to.span)?;
    let (expected, source_interface) = match connection.direction() {
        ConnectionDirection::SourceToTarget => (
            [connection.ports()[0].clone(), connection.ports()[1].clone()],
            connection.interfaces()[0].clone(),
        ),
        ConnectionDirection::TargetToSource => (
            [connection.ports()[1].clone(), connection.ports()[0].clone()],
            connection.interfaces()[1].clone(),
        ),
        ConnectionDirection::Bidirectional => (
            [connection.ports()[0].clone(), connection.ports()[1].clone()],
            connection.interfaces()[0].clone(),
        ),
        ConnectionDirection::Undirected => (
            [connection.ports()[0].clone(), connection.ports()[1].clone()],
            connection.interfaces()[0].clone(),
        ),
    };
    let actual_from = from.model_member()?;
    let actual_to = to.model_member()?;
    let actual = [actual_from.clone(), actual_to.clone()];
    let forward = actual == expected;
    let reverse = connection.direction() == ConnectionDirection::Bidirectional
        && actual == [expected[1].clone(), expected[0].clone()];
    let direction_supported = connection.direction() != ConnectionDirection::Undirected;
    let same_model = from.model_selection() == Some(connection.model_selection())
        && to.model_selection() == Some(connection.model_selection());
    if !same_model || !direction_supported || (!forward && !reverse) {
        refusals.push((
            via.span,
            refusal(ProtocolAnchorCause::ChannelConnectionEnds {
                channel: channel.name.name.clone(),
                connection: via.name.clone(),
                expected: [Box::new(expected[0].clone()), Box::new(expected[1].clone())],
                actual: [Box::new(actual[0].clone()), Box::new(actual[1].clone())],
                span: via.span,
            }),
        ));
        return None;
    }
    let model = models
        .iter()
        .find(|model| model.selection().identity == connection.model_selection());
    let source_interface = if reverse {
        connection.interfaces()[1].clone()
    } else {
        source_interface
    };
    let expected_type = ValueType::Reference(source_interface.clone());
    let conforms = match (model, carries) {
        (Some(model), Some(ValueType::Reference(actual_type))) => model
            .type_key(actual_type.clone())
            .zip(model.type_key(source_interface.clone()))
            .is_some_and(|(actual, expected)| {
                model.model_index().conforms_admitted(actual, expected)
            }),
        _ => false,
    };
    if !conforms {
        let actual = match carries {
            Some(carries) => copied(carries, exact, channel.carries.span, refusals)?,
            None => ValueType::Boolean,
        };
        refusals.push((
            channel.carries.span,
            refusal(ProtocolAnchorCause::ChannelConnectionCarries {
                channel: channel.name.name.clone(),
                expected: Box::new(expected_type),
                actual: Box::new(actual),
                span: channel.carries.span,
            }),
        ));
        return None;
    }
    Some(relationship.key().clone())
}

/// FR-218 "Channels": `ordering fifo by (m: T) { key }`. `T` resolves and
/// is the channel's `carries` type (not compared with a refused `carries`
/// type); `key` is checked through the clause checker over `m` and
/// constants only, reads no model state, and is of a type over which the
/// clause checker admits `=`.
fn check_fifo(
    protocol: &str,
    channel: &ChannelForm,
    (binder, key, key_text): (&ParameterForm, &ExpressionForm, &str),
    carries: Option<&ValueType>,
    keys: &mut Keys<'_, '_, '_>,
    refusals: &mut Vec<(Span, SemanticCheckRefusal)>,
) -> Option<CheckedOrdering> {
    let name = channel.name.name.as_str();
    let binder_type = match resolve_form(
        &keys.declarations.scope.for_declaration(protocol, keys.exact()),
        &binder.value_type,
    ) {
        Ok(binder_type) => binder_type,
        Err(error) => {
            refusals.push((
                error.span,
                refusal(ProtocolAnchorCause::BinderType {
                    binder: binder.name.name.clone(),
                    fault: error.fault,
                    span: error.span,
                }),
            ));
            return None;
        }
    };
    if let Some(carries) = carries {
        if *carries != binder_type {
            let expected = copied(carries, keys.exact(), binder.value_type.span, refusals)?;
            refusals.push((
                binder.value_type.span,
                refusal(ProtocolAnchorCause::CarriesMismatch {
                    channel: name.to_owned(),
                    expected: Box::new(expected),
                    actual: Box::new(binder_type),
                    span: binder.value_type.span,
                }),
            ));
            return None;
        }
    }
    let bound = [(
        binder.name.name.clone(),
        copied(&binder_type, keys.exact(), binder.value_type.span, refusals)?,
    )];
    // The key is lowered into the channel's node, so its tree is rooted at
    // that channel's own key site (FR-096).
    let site = protocol_location(protocol, ProtocolSite::ChannelKey(name));
    if let (Some(query), Some(profile), Some(span)) =
        (keys.declarations.scope.authoring.as_ref(), keys.profile, key.spans.at(&[]))
    {
        if keys.cx.source_owner().is_none_or(|owner| owner == query.source().reference()) {
            query.direct_context(span, profile, profile);
            query.direct_context(binder.name.span, profile, profile);
            query.definition_with(binder.name.span, || super::authoring::Target::Binder(
                super::authoring::binding_site(&site, 0),
            ));
        }
    }
    let body = match keys.type_key(key, &bound, Goal::Infer, &site) {
        Ok(body) => body,
        Err(SemanticCheckRefusal { location, cause }) => {
            let span = span_of(key, &location);
            let wrapped = if wraps(&cause) && cause.cause().is_some() {
                refusal(ProtocolAnchorCause::KeyClause {
                    channel: name.to_owned(),
                    cause: Box::new(*cause),
                    span,
                })
            } else {
                // A reached limit, a cancellation or a fault keeps its own
                // cause.
                SemanticCheckRefusal { location, cause }
            };
            refusals.push((span, wrapped));
            return None;
        }
    };
    let reads = model_state_reads(&body, key, None);
    if !reads.is_empty() {
        for span in reads {
            refusals.push((
                span,
                refusal(ProtocolAnchorCause::KeyModelState {
                    channel: name.to_owned(),
                    span,
                }),
            ));
        }
        return None;
    }
    let typed_key = {
        let scope = &keys.declarations.scope;
        let (bounds, storage) = (keys.cx.exec.bounds(), keys.cx.exec.storage());
        body.root()
            .value_type()
            .checked_copy(bounds, storage)
            .and_then(|key_type| {
                let reaches = scope.reaches_float(&key_type, bounds, storage)?
                    || scope.reaches_event(&key_type, bounds, storage)?;
                Ok((key_type, reaches))
            })
    };
    let (key_type, reaches) = match typed_key {
        Ok(typed_key) => typed_key,
        Err(stop) => {
            let location = Location::root(Origin::Expression);
            let span = span_of(key, &location);
            refusals.push((span, super::stage_exec::stop_refusal(&location, &stop)));
            return None;
        }
    };
    if reaches {
        let span = span_of(key, &Location::root(Origin::Expression));
        refusals.push((
            span,
            refusal(ProtocolAnchorCause::KeyEquality {
                channel: name.to_owned(),
                operator: "=".to_owned(),
                key_text: key_text.to_owned(),
                key_type: Box::new(key_type),
                span,
            }),
        ));
        return None;
    }
    // `=` over two values of the key's type, as the clause checker types it.
    let equal = ExpressionForm {
        expression: Expression::binary(
            BinaryOperator::Equal,
            Expression::name("left"),
            Expression::name("right"),
        ),
        spans: key.spans.clone(),
    };
    let key_span = span_of(key, &Location::root(Origin::Expression));
    let operands = [
        (
            "left".to_owned(),
            copied(&key_type, keys.exact(), key_span, refusals)?,
        ),
        (
            "right".to_owned(),
            copied(&key_type, keys.exact(), key_span, refusals)?,
        ),
    ];
    if keys
        .type_key(&equal, &operands, Goal::Boolean, &site)
        .is_err()
    {
        let span = span_of(key, &Location::root(Origin::Expression));
        refusals.push((
            span,
            refusal(ProtocolAnchorCause::KeyEquality {
                channel: name.to_owned(),
                operator: "=".to_owned(),
                key_text: key_text.to_owned(),
                key_type: Box::new(key_type),
                span,
            }),
        ));
        return None;
    }
    Some(CheckedOrdering::Fifo(Box::new(
        construct::checked_fifo_ordering(binder.name.name.clone(), binder_type, body, 1),
    )))
}

impl Keys<'_, '_, '_> {
    /// The bounds and storage of this check.
    fn exact(&self) -> Exact<'_> {
        Exact::new(self.cx.exec.bounds(), self.cx.exec.storage())
    }

    /// `form` checked through the clause checker over `bound` alone.
    fn type_key(
        &mut self,
        form: &ExpressionForm,
        bound: &[(String, ValueType)],
        goal: Goal<'_>,
        location: &Location,
    ) -> Result<CheckedBody, SemanticCheckRefusal> {
        let mut nodes = self.nodes;
        let declarations = ClauseDeclarations {
            location,
            ..*self.declarations
        };
        let typed = type_body(form, bound, goal, &declarations, &mut nodes, self.cx);
        self.nodes = nodes;
        typed
    }
}

/// FR-218 "Channels": each `send` and `receive` names a declared channel
/// `via`, and its record binder declares the channel's `carries` type, by
/// type identity. A binder is not compared with a `carries` type that is
/// refused (an object type, or a name that does not resolve), nor with one
/// of two channels of one name; a binder type that does not resolve is
/// refused by `protocol_clause::content`.
fn check_messages(
    protocol: &ProtocolDeclarationForm,
    scope: &Scope,
    exact: Exact<'_>,
    refusals: &mut Vec<(Span, SemanticCheckRefusal)>,
) {
    // Each name's one channel, or `None` for a name two channels declare.
    let mut channels: HashMap<&str, Option<&ChannelForm>> = HashMap::new();
    for channel in &protocol.channels {
        step();
        channels
            .entry(channel.name.name.as_str())
            .and_modify(|held| *held = None)
            .or_insert(Some(channel));
    }
    let records = RecordBinders::new(protocol);
    for (index, declaration) in protocol.declarations.iter().enumerate() {
        let Some(via) = &declaration.channel else {
            continue;
        };
        step();
        let channel = match channels.get(via.name.as_str()) {
            None => {
                refusals.push((
                    via.span,
                    refusal(ProtocolAnchorCause::MissingChannel {
                        node: declaration.name.name.clone(),
                        name: via.name.clone(),
                        span: via.span,
                    }),
                ));
                continue;
            }
            Some(Some(channel)) => *channel,
            // Two channels of one name refuse at their declarations.
            Some(None) => continue,
        };
        let types = scope.for_declaration(&protocol.name.name, exact);
        let Ok(expected) = resolve_form(&types, &channel.carries) else {
            continue;
        };
        if matches!(expected, ValueType::Reference(_) | ValueType::Population(_)) {
            continue;
        }
        let Some(binder) = records.of(protocol, index) else {
            continue;
        };
        let Ok(actual) = resolve_form(&types, &binder.value_type) else {
            continue;
        };
        if actual != expected {
            refusals.push((
                binder.value_type.span,
                refusal(ProtocolAnchorCause::CarriesMismatch {
                    channel: channel.name.name.clone(),
                    expected: Box::new(expected),
                    actual: Box::new(actual),
                    span: binder.value_type.span,
                }),
            ));
        }
    }
}

/// FR-464 "Level": a FIFO channel's message binder is introduced at the
/// binders readable at the clause (`C0`: `over`, the `each` trigger and the
/// protocol captures), and two readable binders of one name refuse
/// `ambiguous_declaration`/`ambiguous-name` at the binder that introduces
/// the second, naming both.
fn refuse_fifo_binder_clashes(
    protocol: &ProtocolDeclarationForm,
    refusals: &mut Vec<(Span, SemanticCheckRefusal)>,
) {
    let readable: BTreeMap<&str, Span> = protocol
        .binders
        .iter()
        .filter(|binder| match binder.kind {
            BinderKind::Input | BinderKind::ActivationParameter => true,
            BinderKind::Capture => binder.scope.is_none(),
            BinderKind::RecordBinder
            | BinderKind::Trigger
            | BinderKind::RetryParameter
            | BinderKind::RecoveryParameter => false,
        })
        .map(|binder| (binder.name.name.as_str(), binder.name.span))
        .collect();
    for channel in &protocol.channels {
        let ChannelOrdering::Fifo { binder, .. } = &channel.ordering.value else {
            continue;
        };
        if let Some(&earlier) = readable.get(binder.name.name.as_str()) {
            refusals.push((
                binder.name.span,
                refusal(ProtocolAnchorCause::Ambiguous {
                    name: binder.name.name.clone(),
                    loci: vec![earlier, binder.name.span],
                    span: binder.name.span,
                }),
            ));
        }
    }
}

/// FR-218 "Channels": two channels of one name refuse at each declaration,
/// naming both in source order. Channels and relationships have separate
/// namespaces, so only channels are compared.
fn refuse_duplicate_channels(
    channels: &[ChannelForm],
    refusals: &mut Vec<(Span, SemanticCheckRefusal)>,
) {
    let mut by_name: BTreeMap<&str, Vec<Span>> = BTreeMap::new();
    for channel in channels {
        by_name
            .entry(channel.name.name.as_str())
            .or_default()
            .push(channel.name.span);
    }
    for (name, loci) in by_name {
        if loci.len() < 2 {
            continue;
        }
        for &span in &loci {
            refusals.push((
                span,
                refusal(ProtocolAnchorCause::Ambiguous {
                    name: name.to_owned(),
                    loci: loci.clone(),
                    span,
                }),
            ));
        }
    }
}

/// FR-218 "Control constructs" and "Admission for emission": a join names
/// branches of its own `parallel`, and its policy is sound for the labels it
/// lists. A label listed twice is one joined label.
fn check_join(
    protocol: &ProtocolDeclarationForm,
    parallel: &ParallelForm,
    refusals: &mut Vec<(Span, SemanticCheckRefusal)>,
) {
    // A join other than `all` leaves branches outstanding, so it must say
    // what becomes of them (FR-218-AC-40); this is independent of the list.
    if parallel.join.value != JoinPolicy::All && parallel.outstanding.is_none() {
        refusals.push((
            parallel.join.span,
            refusal(ProtocolAnchorCause::JoinList {
                parallel: parallel.name.name.clone(),
                fault: JoinFault::NoOutstandingRule,
                span: parallel.join.span,
            }),
        ));
    }
    let branches: BTreeSet<&str> = parallel
        .branches
        .iter()
        .map(|branch| branch.name.as_str())
        .collect();
    let mut unknown = false;
    for label in &parallel.labels {
        if branches.contains(label.name.as_str()) {
            continue;
        }
        unknown = true;
        // The lexical scope the label is written in: the control's own
        // enclosing named controls, then the control itself.
        let mut scope: Vec<String> = protocol
            .declarations
            .get(parallel.declaration)
            .map(|declaration| {
                protocol
                    .scope_names(declaration.scope)
                    .into_iter()
                    .map(|name| name.name.clone())
                    .collect()
            })
            .unwrap_or_default();
        scope.push(parallel.name.name.clone());
        refusals.push((
            label.span,
            refusal(ProtocolAnchorCause::Missing {
                segments: vec![label.name.clone()],
                segment: label.name.clone(),
                scope,
                span: label.span,
            }),
        ));
    }
    if unknown {
        return;
    }

    let joined: BTreeSet<&str> = parallel
        .labels
        .iter()
        .map(|label| label.name.as_str())
        .collect();
    let (fault, span) = match &parallel.join.value {
        JoinPolicy::All => {
            let omitted = parallel
                .branches
                .iter()
                .find(|branch| !joined.contains(branch.name.as_str()));
            (
                omitted.map(|branch| JoinFault::OmitsBranch {
                    branch: branch.name.clone(),
                }),
                parallel.labels_span,
            )
        }
        JoinPolicy::Quorum(count) => {
            let above = match usize::try_from(*count) {
                Ok(count) => count > joined.len(),
                Err(_) => true,
            };
            let fault = if *count < 1 {
                Some(JoinFault::QuorumBelowOne)
            } else if above {
                Some(JoinFault::QuorumAboveLabels {
                    labels: joined.len(),
                })
            } else {
                None
            };
            (fault, parallel.quorum_count.unwrap_or(parallel.labels_span))
        }
        JoinPolicy::Any | JoinPolicy::Predicate(_) => (
            joined.is_empty().then_some(JoinFault::NoLabel),
            parallel.labels_span,
        ),
    };
    if let Some(fault) = fault {
        refusals.push((
            span,
            refusal(ProtocolAnchorCause::JoinList {
                parallel: parallel.name.name.clone(),
                fault,
                span,
            }),
        ));
    }
}

/// FR-211, FR-212: a protocol clause holds at most one `terminal` member and
/// at most one `scheduling` member. A second of a kind refuses
/// `ambiguous_declaration`/`ambiguous-name` at its own span, naming the
/// first.
fn refuse_repeated_members(
    protocol: &ProtocolDeclarationForm,
    refusals: &mut Vec<(Span, SemanticCheckRefusal)>,
) {
    let mut first_terminal = None;
    let mut first_scheduling = None;
    for member in &protocol.members {
        let (name, first) = match member {
            ProtocolMemberForm::Terminal(_) => ("terminal", &mut first_terminal),
            ProtocolMemberForm::Scheduling(_) => ("scheduling", &mut first_scheduling),
        };
        let span = member.span();
        match *first {
            None => *first = Some(span),
            Some(earlier) => refusals.push((
                span,
                refusal(ProtocolAnchorCause::Ambiguous {
                    name: name.to_owned(),
                    loci: vec![earlier, span],
                    span,
                }),
            )),
        }
    }
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod model_state_tests;

#[cfg(all(test, not(feature = "test-heavy")))]
mod control_region_tests;

#[cfg(all(test, not(feature = "test-heavy")))]
mod tests {
    use filament_semantic_value::checking::CheckMode;
    use filament_semantic_value::checking::CheckingLimits;
    use filament_semantic_value::protocol::{
        ChannelCapacity, ChannelDelivery, ChannelOverflow, LossSelector,
    };
    use fsl_forms::build_unit;
    use fsl_foundation::SourceIdentity;
    use ix_trace_rs::trace;

    use super::super::{
        ChannelEnd, CheckCause, JoinFault, PackageDeclarations, ProtocolAnchorCause,
        SemanticCheckRefusal, SourceCheckedGraph,
    };
    use super::CheckedChannel;

    mod attempt_fixture {
        use crate as semantics;
        include!("../../tests/fixtures/protocol_attempt.rs");
    }
    use attempt_fixture::{attempt_flow, m_actor_model, shared_binder_protocols, HEADER};

    const RECORD: &str = "record Plain { ready: Boolean; }\n\
        enum Color { Red, Blue, }\n";

    const RUN: &str = "sequence Main { attempt Tried by Seller on M::Actor::op contracts [] \
        as (tried: Boolean) { true }; }";

    const ENDS: &str = "from Seller to Buyer";

    /// The base protocol of these tests: two roles on `M::Actor`, `members`
    /// between the roles and `run`, and the given run control.
    fn pipeline(members: &str, run: &str) -> String {
        format!(
            "{RECORD}protocol Pipeline using pp over (input: M::Actor) on origin {{\n\
             role Seller on M::Actor;\n\
             role Buyer on M::Actor;\n\
             {members}\n\
             run {run}\n\
             finish End as (outcome: Boolean) {{ true }};\n\
             }}"
        )
    }

    fn channel(
        name: &str,
        ends: &str,
        carries: &str,
        delivery: &str,
        capacity: &str,
        overflow: &str,
    ) -> String {
        format!(
            "channel {name} {ends} carries {carries} ordering unordered delivery {delivery} \
             capacity {capacity} overflow {overflow};"
        )
    }

    fn pay() -> String {
        channel("Pay", ENDS, "Plain", "at-least-once", "2", "block")
    }

    fn parallel(join: &str) -> String {
        format!(
            "parallel P {{ \
             branch east sequence E {{ attempt Tried by Seller on M::Actor::op contracts [] \
             as (tried: Boolean) {{ true }}; }} \
             branch west sequence W {{ }} }} \
             join {join};"
        )
    }

    fn assemble(declarations: &str) -> (String, PackageDeclarations) {
        let qsl3309_parser_context = fsl_cst::ParserContext::new();
        let text = format!("{HEADER}{declarations}\n");
        let parsed = fsl_cst::parse(
            &qsl3309_parser_context,
            SourceIdentity::new("a", "u"),
            "unit.native",
            text.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
        )
        .expect("S1 reads the unit");
        assert!(parsed.is_admissible(), "{text}: {:?}", parsed.diagnostics());
        let unit = build_unit(&parsed).expect("S2 builds the unit");
        let assembled = PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            "fixture".to_owned(),
            unit,
            vec![m_actor_model()],
            Vec::new(),
            crate::check::test_exact::bounds(),
            crate::check::test_exact::storage(),
        )
        .unwrap_or_else(|refusal| panic!("{declarations}: the assembler refuses: {refusal:?}"));
        (text, assembled)
    }

    fn refusals(declarations: &str) -> (String, Vec<SemanticCheckRefusal>) {
        let (text, assembled) = assemble(declarations);
        match assembled.check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::check::test_support::ZeroRewardEvaluator,
        ) {
            Err(refusals) => (text, refusals),
            Ok(_) => panic!("{declarations}: checking refuses"),
        }
    }

    fn checks(declarations: &str) -> SourceCheckedGraph {
        let (_, assembled) = assemble(declarations);
        assembled
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &crate::check::test_support::ZeroRewardEvaluator,
            )
            .unwrap_or_else(|refusals| panic!("{declarations}: {refusals:?}"))
    }

    fn causes(refusals: &[SemanticCheckRefusal]) -> Vec<&ProtocolAnchorCause> {
        refusals
            .iter()
            .map(|refusal| match refusal.cause.as_ref() {
                CheckCause::ProtocolAnchor(cause) => cause.as_ref(),
                other => panic!("a ProtocolAnchor cause, got {other:?}"),
            })
            .collect()
    }

    fn located<'t>(text: &'t str, cause: &ProtocolAnchorCause) -> &'t str {
        let span = cause.span();
        &text[span.start..span.end]
    }

    /// The one refusal `declarations` checks to, as its text, cause, code
    /// and tag.
    fn only_refusal(declarations: &str) -> (String, ProtocolAnchorCause, &'static str, String) {
        let (text, found) = refusals(declarations);
        if found.len() != 1 {
            panic!("{declarations}: one refusal, got {found:?}");
        }
        let refusal = found.into_iter().next().expect("one refusal");
        let code = refusal.cause.code().as_str();
        let tag = refusal.cause.cause().unwrap_or_default().to_owned();
        let CheckCause::ProtocolAnchor(cause) = *refusal.cause else {
            panic!("a ProtocolAnchor cause, got {refusal:?}");
        };
        (text, cause.into_inner(), code, tag)
    }

    /// FR-218-AC-10 and FR-218 "Channels" (TC-1056 rows 1 to 4): a `to` role that is no
    /// declared role, both ends undeclared, an unresolved payload type and
    /// two channels of one name each refuse at the name with the members the
    /// requirement retains.
    #[trace("TC-1056", "FR-218-AC-10")]
    #[test]
    fn a_channel_naming_nothing_the_protocol_declares_refuses_at_the_name() {
        let base = pipeline(&pay(), RUN);
        checks(&base);

        let source = base.replacen("to Buyer", "to Absent", 1);
        let (text, cause, code, tag) = only_refusal(&source);
        assert_eq!(
            (code, tag.as_str()),
            ("missing_declaration", "missing-name")
        );
        let ProtocolAnchorCause::ChannelRole {
            channel, end, name, ..
        } = &cause
        else {
            panic!("a ChannelRole cause, got {cause:?}");
        };
        assert_eq!(
            (channel.as_str(), *end, name.as_str()),
            ("Pay", ChannelEnd::To, "Absent")
        );
        assert_eq!(located(&text, &cause), "Absent");

        let source = base.replacen("from Seller to Buyer", "from Nobody to Absent", 1);
        let (text, found) = refusals(&source);
        let found_causes = causes(&found);
        let ends: Vec<(ChannelEnd, &str)> = found_causes
            .iter()
            .map(|cause| match cause {
                ProtocolAnchorCause::ChannelRole { end, .. } => (*end, located(&text, cause)),
                other => panic!("a ChannelRole cause, got {other:?}"),
            })
            .collect();
        assert_eq!(
            ends,
            [(ChannelEnd::From, "Nobody"), (ChannelEnd::To, "Absent")]
        );

        let source = base.replacen("carries Plain", "carries M::Absent", 1);
        let (text, cause, code, tag) = only_refusal(&source);
        assert_eq!(
            (code, tag.as_str()),
            ("missing_declaration", "missing-name")
        );
        let ProtocolAnchorCause::ChannelType { channel, fault, .. } = &cause else {
            panic!("a ChannelType cause, got {cause:?}");
        };
        assert_eq!(channel, "Pay");
        assert_eq!(
            *fault,
            super::super::type_form::TypeFormFault::MissingQualifiedName("M::Absent".into())
        );
        assert_eq!(located(&text, &cause), "M::Absent");

        let source = pipeline(&format!("{}\n{}", pay(), pay()), RUN);
        let (text, found) = refusals(&source);
        let found_causes = causes(&found);
        assert_eq!(found_causes.len(), 2, "{found:?}");
        for cause in &found_causes {
            let ProtocolAnchorCause::Ambiguous { name, loci, .. } = cause else {
                panic!("an Ambiguous cause, got {cause:?}");
            };
            assert_eq!(name, "Pay");
            assert_eq!(loci.len(), 2);
            assert_eq!(located(&text, cause), "Pay");
        }
        assert!(found_causes[0].span().start < found_causes[1].span().start);
        for refusal in &found {
            assert_eq!(refusal.cause.code().as_str(), "ambiguous_declaration");
            assert_eq!(refusal.cause.cause(), Some("ambiguous-name"));
        }
    }

    fn recorded(graph: &SourceCheckedGraph) -> &[CheckedChannel] {
        graph
            .checked()
            .protocol("Pipeline")
            .expect("the checked protocol")
            .channels()
    }

    /// FR-218-AC-27 (TC-1056 row 51): a second protocol `Billing` that also
    /// declares `channel Pay` with the same premises checks; the checked
    /// clauses hold `Pipeline`'s `Pay` and `Billing`'s `Pay`, each recorded
    /// under its protocol with the handle `Pay`, so their qualified names
    /// differ and their handles are equal.
    #[trace("TC-1056", "FR-218-AC-27")]
    #[test]
    fn a_channel_name_is_qualified_by_its_protocol() {
        let billing = pipeline(&pay(), RUN)
            .replacen("protocol Pipeline", "protocol Billing", 1)
            .replacen(RECORD, "", 1);
        let graph = checks(&format!("{}\n{billing}", pipeline(&pay(), RUN)));
        let held: Vec<(&str, &str)> = graph
            .checked()
            .protocols()
            .iter()
            .flat_map(|protocol| {
                protocol
                    .channels()
                    .iter()
                    .map(|channel| (protocol.name(), channel.name()))
            })
            .collect();
        assert_eq!(held, [("Pipeline", "Pay"), ("Billing", "Pay")]);
        let [first, second] = &held[..] else {
            unreachable!("two channels")
        };
        assert_eq!(first.1, second.1, "equal handles");
        assert_ne!(first, second, "different qualified identities");
    }

    /// FR-218-AC-21 and FR-218-AC-13 (TC-1065 rows 1 and 3, TC-1056 rows 13
    /// and 14): the five overflow policies are recorded as written whatever
    /// the delivery policy is, and two channels that differ in exactly one
    /// premise, the loss selector included, are different checked channels.
    #[trace("TC-1065", "FR-218-AC-21")]
    #[trace("TC-1056", "FR-218-AC-13")]
    #[test]
    fn every_premise_is_recorded_as_written_and_none_is_derived_from_another() {
        let channels: Vec<String> = [
            ("reject", "unknown"),
            ("block", "at-most-once"),
            ("loss head", "at-least-once"),
            ("loss tail", "exactly-once-premise"),
            ("loss new", "unknown"),
        ]
        .iter()
        .enumerate()
        .map(|(index, (overflow, delivery))| {
            channel(&format!("C{index}"), ENDS, "Plain", delivery, "2", overflow)
        })
        .collect();
        let graph = checks(&pipeline(&channels.join("\n"), RUN));
        let overflows: Vec<ChannelOverflow> = recorded(&graph)
            .iter()
            .map(|checked| checked.overflow())
            .collect();
        assert_eq!(
            overflows,
            [
                ChannelOverflow::Reject,
                ChannelOverflow::Block,
                ChannelOverflow::Loss(LossSelector::Head),
                ChannelOverflow::Loss(LossSelector::Tail),
                ChannelOverflow::Loss(LossSelector::New),
            ]
        );

        let variants = [
            ("exactly-once-premise", "loss head"),
            ("at-most-once", "loss head"),
            ("exactly-once-premise", "loss tail"),
            ("exactly-once-premise", "loss new"),
        ];
        let channels: Vec<String> = variants
            .iter()
            .enumerate()
            .map(|(index, (delivery, overflow))| {
                channel(
                    &format!("V{index}"),
                    ENDS,
                    "Plain",
                    delivery,
                    "symbolic(Bound)",
                    overflow,
                )
            })
            .collect();
        let graph = checks(&pipeline(&channels.join("\n"), RUN));
        let [base, delivery, tail, new] = recorded(&graph) else {
            panic!("four channels: {:?}", recorded(&graph));
        };
        assert!(matches!(
            base.ordering(),
            super::CheckedOrdering::Unordered
        ));
        assert_eq!(base.delivery(), ChannelDelivery::ExactlyOncePremise);
        assert_eq!(
            base.capacity(),
            &ChannelCapacity::Symbolic("Bound".to_owned())
        );
        assert_eq!(base.overflow(), ChannelOverflow::Loss(LossSelector::Head));
        assert_eq!((base.from(), base.to()), ("Seller", "Buyer"));

        // Each variant differs from the base in its one premise alone.
        assert_eq!(delivery.delivery(), ChannelDelivery::AtMostOnce);
        assert_eq!(delivery.overflow(), base.overflow());
        assert_eq!(delivery.capacity(), base.capacity());
        assert_eq!(tail.overflow(), ChannelOverflow::Loss(LossSelector::Tail));
        assert_eq!(tail.delivery(), base.delivery());
        assert_eq!(new.overflow(), ChannelOverflow::Loss(LossSelector::New));
        assert_eq!(new.delivery(), base.delivery());
        let same_but_place = |other: &CheckedChannel| {
            filament_checked::construct::checked_channel(
                base.name().to_owned(),
                other.from().to_owned(),
                other.to().to_owned(),
                crate::check::test_exact::copied(other.carries()),
                other.connection().cloned(),
                match other.ordering() {
                    super::CheckedOrdering::Unordered => super::CheckedOrdering::Unordered,
                    super::CheckedOrdering::Fifo(_) => {
                        panic!("the fixture channels are unordered")
                    }
                },
                other.delivery(),
                other.capacity().clone(),
                other.overflow(),
            )
        };
        // A checked channel compares by its derived `Debug` form: every field.
        let text = |channel: &CheckedChannel| format!("{channel:?}");
        assert_ne!(text(base), text(&same_but_place(delivery)));
        assert_ne!(text(base), text(&same_but_place(tail)));
        assert_ne!(text(base), text(&same_but_place(new)));
        assert_ne!(
            text(&same_but_place(tail)),
            text(&same_but_place(new))
        );
    }

    /// FR-509-AC-2/AC-3 (TC-1304): valid u64 intervals are retained as
    /// independent channel premises, while a descending interval refuses at
    /// its authored bounds.
    #[trace("FR-509-AC-2", "FR-509-AC-3", "TC-1304")]
    #[test]
    fn delivery_interval_checks_order_and_retains_valid_bounds() {
        for (spelling, lower, upper) in [
            ("[2,2]", 2, 2),
            ("[0,0]", 0, 0),
            ("[0,18446744073709551615]", 0, u64::MAX),
        ] {
            let graph = checks(&pipeline(
                &channel("Pay", ENDS, "Plain", spelling, "2", "block"),
                RUN,
            ));
            let [checked] = recorded(&graph) else {
                panic!("one checked channel: {:?}", recorded(&graph));
            };
            assert_eq!(
                checked.delivery(),
                ChannelDelivery::Between { lower, upper }
            );
            assert_eq!(checked.capacity(), &ChannelCapacity::Literal(2));
            assert_eq!(checked.overflow(), ChannelOverflow::Block);
        }

        let source = pipeline(&channel("Pay", ENDS, "Plain", "[4,3]", "2", "block"), RUN);
        let (text, cause, code, tag) = only_refusal(&source);
        assert_eq!((code, tag.as_str()), ("ill_typed", "type-mismatch"));
        assert_eq!(located(&text, &cause), "[4,3]");
        assert!(matches!(
            cause,
            ProtocolAnchorCause::ChannelDeliveryRange {
                lower: 4,
                upper: 3,
                ..
            }
        ));
    }

    /// FR-218-AC-22 (TC-1065 rows 4 and 5): two cases or two branches of
    /// one label refuse at both labels in source order, and a `choice` with
    /// one case and a `parallel` with one branch fail at the parser; two
    /// cases and two branches check.
    #[trace("TC-1065", "FR-218-AC-22")]
    #[test]
    fn equal_case_or_branch_labels_refuse_and_a_single_one_fails_at_the_parser() {
        let qsl3309_parser_context = fsl_cst::ParserContext::new();
        let choice = "choice Decide by Buyer visible () { \
            case shipped when { true } sequence A { } \
            case shipped when { false } sequence B { } }";
        let parallel_run = "parallel P { branch east sequence E { } branch east sequence W { } } \
            join all [east];";
        for (run, label) in [(choice, "shipped"), (parallel_run, "east")] {
            let (text, found) = refusals(&pipeline("", run));
            let found_causes = causes(&found);
            assert_eq!(found_causes.len(), 2, "{found:?}");
            for cause in &found_causes {
                let ProtocolAnchorCause::Ambiguous { name, loci, .. } = cause else {
                    panic!("an Ambiguous cause, got {cause:?}");
                };
                assert_eq!(name, label);
                assert_eq!(loci.len(), 2);
                assert_eq!(located(&text, cause), label);
            }
            assert!(found_causes[0].span().start < found_causes[1].span().start);
            for refusal in &found {
                assert_eq!(refusal.cause.code().as_str(), "ambiguous_declaration");
                assert_eq!(refusal.cause.cause(), Some("ambiguous-name"));
            }
        }

        for run in [
            "choice Decide by Buyer visible () { case shipped when { true } sequence A { } }",
            "parallel P { branch east sequence E { } } join all [east];",
        ] {
            let text = format!("{HEADER}{}\n", pipeline("", run));
            let parsed = fsl_cst::parse(
                &qsl3309_parser_context,
                SourceIdentity::new("a", "u"),
                "unit.native",
                text.as_bytes(),
                fsl_cst::SyntaxLimits::default(),
            )
            .expect("S1 reads the unit");
            assert!(!parsed.is_admissible(), "{run}");
        }
        checks(&pipeline("", &parallel("all [east, west]")));
        checks(&pipeline(
            "",
            "choice Decide by Buyer visible () { \
             case shipped when { true } sequence A { } \
             case held when { false } sequence B { } }",
        ));
    }

    /// FR-218-AC-23 (TC-1065 rows 6 and 7): an unsound join list refuses
    /// `invalid_package`/`invalid-value` at the list, or at the count for a
    /// quorum. An empty list refuses at S1. Sound lists check and a label
    /// listed twice joins once.
    #[trace("TC-1065", "FR-218-AC-23")]
    #[test]
    fn an_unsound_join_refuses_at_the_list_or_the_quorum_count() {
        let qsl3309_parser_context = fsl_cst::ParserContext::new();
        for (join, located_at, expected) in [
            (
                "all [east]",
                "[east]",
                JoinFault::OmitsBranch {
                    branch: "west".to_owned(),
                },
            ),
            (
                "quorum(0) [east, west] outstanding cancel",
                "0",
                JoinFault::QuorumBelowOne,
            ),
            (
                "quorum(3) [east, west] outstanding cancel",
                "3",
                JoinFault::QuorumAboveLabels { labels: 2 },
            ),
        ] {
            let (text, cause, code, tag) = only_refusal(&pipeline("", &parallel(join)));
            assert_eq!((code, tag.as_str()), ("invalid_package", "invalid-value"));
            let ProtocolAnchorCause::JoinList {
                parallel, fault, ..
            } = &cause
            else {
                panic!("a JoinList cause, got {cause:?}");
            };
            assert_eq!(parallel, "P");
            assert_eq!(*fault, expected, "{join}");
            assert_eq!(located(&text, &cause), located_at, "{join}");
        }
        let text = format!(
            "{HEADER}{}\n",
            pipeline("", &parallel("any [] outstanding cancel"))
        );
        let parsed = fsl_cst::parse(
            &qsl3309_parser_context,
            SourceIdentity::new("a", "u"),
            "unit.native",
            text.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
        )
        .expect("S1 reads the unit");
        assert!(!parsed.is_admissible());
        let [diagnostic] = parsed.diagnostics() else {
            panic!("one syntax diagnostic, got {:?}", parsed.diagnostics());
        };
        assert_eq!(diagnostic.code, fsl_cst::CompleteCode::InvalidSyntax);
        assert_eq!(diagnostic.cause, fsl_cst::CompleteCause::UnexpectedToken);
        let span = diagnostic.byte_span().expect("a located diagnostic");
        assert_eq!(
            span.start,
            text.find("[] outstanding").expect("the join list") + 1
        );
        assert_eq!(&text[span.start..span.end], "]");
        for join in [
            "all [east, west]",
            "quorum(2) [east, west] outstanding cancel",
            "any [east] outstanding continue",
            "all [east, west, east]",
        ] {
            checks(&pipeline("", &parallel(join)));
        }
        // A label listed twice is one joined label.
        let (_, cause, ..) = only_refusal(&pipeline(
            "",
            &parallel("quorum(3) [east, west, east] outstanding cancel"),
        ));
        assert!(matches!(
            cause,
            ProtocolAnchorCause::JoinList {
                fault: JoinFault::QuorumAboveLabels { labels: 2 },
                ..
            }
        ));
    }

    /// FR-218-AC-40 (TC-663 step 10): a join other than `all` with no
    /// `outstanding` rule refuses `invalid_package`/`invalid-value` at the
    /// join; the same joins with a rule check, and `join all` needs none.
    #[trace("TC-663", "FR-218-AC-40")]
    #[test]
    fn a_non_all_join_with_no_outstanding_rule_refuses_at_the_join() {
        let function = "function f using v(x: Boolean): Boolean pure { x }";
        let run = |join: &str| {
            format!(
                "{function}\n{}",
                pipeline(
                    "",
                    &format!(
                        "parallel P {{ branch a sequence A {{ }} branch b sequence B {{ }} }} \
                         join {join};"
                    ),
                )
            )
        };
        for join in ["any [a]", "quorum(1) [a, b]", "predicate(f) [a]"] {
            let declarations = run(join);
            let (text, cause, code, tag) = only_refusal(&declarations);
            assert_eq!((code, tag.as_str()), ("invalid_package", "invalid-value"));
            let ProtocolAnchorCause::JoinList {
                parallel, fault, ..
            } = &cause
            else {
                panic!("a JoinList cause, got {cause:?}");
            };
            assert_eq!(parallel, "P");
            assert_eq!(*fault, JoinFault::NoOutstandingRule, "{join}");
            assert!(join.starts_with(located(&text, &cause)), "{join}");
            for rule in ["cancel", "continue"] {
                checks(&run(&format!("{join} outstanding {rule}")));
            }
        }
        checks(&run("all [a, b]"));
    }

    /// FR-218 "Control constructs": a join naming a label that is no branch
    /// of its `parallel` refuses `missing_declaration`/`missing-name` at the
    /// label, and only there.
    #[trace("TC-1065")]
    #[test]
    fn a_join_naming_no_branch_refuses_at_the_label() {
        let (text, cause, code, tag) = only_refusal(&pipeline("", &parallel("all [east, middle]")));
        assert_eq!(
            (code, tag.as_str()),
            ("missing_declaration", "missing-name")
        );
        let ProtocolAnchorCause::Missing {
            segments,
            segment,
            scope,
            ..
        } = &cause
        else {
            panic!("a Missing cause, got {cause:?}");
        };
        assert_eq!(segments, &["middle".to_owned()]);
        assert_eq!(segment, "middle");
        assert_eq!(scope, &["P".to_owned()]);
        assert_eq!(located(&text, &cause), "middle");
    }

    /// The record and object cases only (no criterion is claimed whole): a
    /// role on a record type and a channel carrying an object type refuse
    /// `invalid_model_binding`/`malformed-declaration` at the type name, and
    /// a role on an object type and channels carrying a record, an enum and
    /// a scalar check.
    #[trace("TC-1065")]
    #[test]
    fn a_role_on_a_record_and_a_channel_of_an_object_refuse_at_the_type_name() {
        let source =
            pipeline(&pay(), RUN).replacen("role Seller on M::Actor", "role Seller on Plain", 1);
        let (text, cause, code, tag) = only_refusal(&source);
        assert_eq!(
            (code, tag.as_str()),
            ("invalid_model_binding", "malformed-declaration")
        );
        let ProtocolAnchorCause::RoleModel { role, context, .. } = &cause else {
            panic!("a RoleModel cause, got {cause:?}");
        };
        assert_eq!((role.as_str(), context.as_str()), ("Seller", "Plain"));
        assert_eq!(located(&text, &cause), "Plain");

        let source = pipeline(&pay(), RUN).replacen("carries Plain", "carries M::Actor", 1);
        let (text, cause, code, tag) = only_refusal(&source);
        assert_eq!(
            (code, tag.as_str()),
            ("invalid_model_binding", "malformed-declaration")
        );
        let ProtocolAnchorCause::ChannelCarriesObject {
            channel: channel_name,
            name,
            ..
        } = &cause
        else {
            panic!("a ChannelCarriesObject cause, got {cause:?}");
        };
        assert_eq!((channel_name.as_str(), name.as_str()), ("Pay", "M::Actor"));
        assert_eq!(located(&text, &cause), "M::Actor");

        let channels: Vec<String> = ["Plain", "Color", "Boolean"]
            .iter()
            .enumerate()
            .map(|(index, carries)| {
                channel(
                    &format!("C{index}"),
                    ENDS,
                    carries,
                    "unknown",
                    "1",
                    "reject",
                )
            })
            .collect();
        let graph = checks(&pipeline(&channels.join("\n"), RUN));
        assert_eq!(recorded(&graph).len(), 3);
    }

    /// FR-211, FR-212: a second `terminal` or `scheduling` member refuses
    /// `ambiguous_declaration`/`ambiguous-name` at its own span, naming the
    /// first; one of each checks.
    #[trace("TC-656")]
    #[test]
    fn a_second_terminal_or_scheduling_member_refuses_at_its_span() {
        checks(&pipeline("terminal any;\nscheduling adversarial;", RUN));
        for (members, member, name) in [
            ("terminal any;\nterminal any;", "terminal any;", "terminal"),
            (
                "scheduling adversarial;\nscheduling adversarial;",
                "scheduling adversarial;",
                "scheduling",
            ),
        ] {
            let (text, cause, code, tag) = only_refusal(&pipeline(members, RUN));
            assert_eq!(
                (code, tag.as_str()),
                ("ambiguous_declaration", "ambiguous-name")
            );
            let ProtocolAnchorCause::Ambiguous {
                name: found, loci, ..
            } = &cause
            else {
                panic!("an Ambiguous cause, got {cause:?}");
            };
            assert_eq!(found, name);
            assert_eq!(located(&text, &cause), member);
            assert_eq!(loci.len(), 2);
            assert_eq!(&text[loci[0].start..loci[0].end], member);
            assert!(loci[0].start < loci[1].start);
            assert_eq!(loci[1], cause.span());
        }
    }

    /// FR-212: a protocol records `Adversarial` for its `scheduling
    /// adversarial` member and `Fair` for none.
    #[trace("TC-657")]
    #[test]
    fn the_scheduling_member_is_part_of_the_checked_protocol() {
        use filament_checked::model::protocol::CheckedScheduling;
        for (members, expected) in [
            ("", CheckedScheduling::Fair),
            ("terminal any;", CheckedScheduling::Fair),
            ("scheduling adversarial;", CheckedScheduling::Adversarial),
        ] {
            let graph = checks(&pipeline(members, RUN));
            let checked = graph
                .checked()
                .protocol("Pipeline")
                .expect("the checked protocol");
            assert_eq!(checked.scheduling(), expected, "{members}");
        }
    }

    /// FR-218-AC-31 (TC-1065): an admitted Boolean function is recorded on
    /// the checked predicate join.
    #[trace("TC-1065", "FR-218-AC-31")]
    #[test]
    fn a_predicate_join_resolves_its_function_and_is_checked() {
        let function = "function done using v(east: Boolean, west: Boolean): Boolean pure \
            { east and west }";
        let declarations = format!(
            "{function}\n{}",
            pipeline(
                "",
                &parallel("predicate(done) [east, west] outstanding cancel")
            )
        );
        let graph = checks(&declarations);
        let checked = graph
            .checked()
            .protocol("Pipeline")
            .expect("checked protocol");
        let [parallel] = checked.parallels() else {
            panic!("one checked parallel: {:?}", checked.parallels());
        };
        let filament_checked::model::protocol::CheckedJoinPolicy::Predicate { function } =
            &parallel.policy()
        else {
            panic!(
                "predicate join holds a checked function key: {:?}",
                parallel.policy()
            );
        };
        assert_eq!(
            *function,
            graph.function_identity("done").expect("function key")
        );
    }

    /// FR-218-AC-31: predicate joins refuse unresolved names, non-functions
    /// and functions whose signature does not match the distinct labels.
    #[trace("TC-1065", "FR-218-AC-31")]
    #[test]
    fn predicate_join_checks_name_kind_and_signature() {
        let run = parallel("predicate(done) [east, west] outstanding cancel");
        let cases = [
            ("", "missing_declaration", "missing-name"),
            (
                "predicate done using v(east: Boolean, west: Boolean): Boolean \
                 { east and west }",
                "ill_typed",
                "operator-ineligible",
            ),
            (
                "function done using v(east: Boolean, west: Boolean, third: Boolean): Boolean \
                 pure { east and west }",
                "ill_typed",
                "type-mismatch",
            ),
            (
                "function done using v(east: Boolean, west: Int[0, 1]): Boolean pure \
                 { east }",
                "ill_typed",
                "type-mismatch",
            ),
            (
                "function done using v(east: Boolean, west: Boolean): Int[0, 1] pure \
                 { 0 }",
                "ill_typed",
                "type-mismatch",
            ),
        ];
        for (function, expected_code, expected_tag) in cases {
            let declarations = format!("{function}\n{}", pipeline("", &run));
            let (text, cause, code, tag) = only_refusal(&declarations);
            assert_eq!((code, tag.as_str()), (expected_code, expected_tag));
            assert_eq!(located(&text, &cause), "done");
            match (expected_tag, &cause) {
                ("missing-name", ProtocolAnchorCause::JoinFunctionMissing { function, .. }) => {
                    assert_eq!(function, "done");
                }
                (
                    "operator-ineligible",
                    ProtocolAnchorCause::JoinFunctionKind { function, kind, .. },
                ) => {
                    assert_eq!(function, "done");
                    assert_eq!(*kind, "predicate");
                }
                ("type-mismatch", ProtocolAnchorCause::JoinFunctionType { function, .. }) => {
                    assert_eq!(function, "done");
                }
                (other, found) => panic!("{other}: unexpected cause {found:?}"),
            }
        }
    }

    /// A protocol with no channel, join or `terminal`/`scheduling` member
    /// checks as it did, and a channel beside an attempt flow is recorded.
    #[trace("TC-513")]
    #[test]
    fn protocols_without_controls_check_as_before_and_a_channel_beside_them_is_recorded() {
        checks(&shared_binder_protocols());
        let flow = attempt_flow("Flow", "");
        let graph = checks(&flow);
        assert!(graph
            .checked()
            .protocol("Flow")
            .expect("the checked protocol")
            .channels()
            .is_empty());

        let with_channel = flow.replacen(
            "run sequence",
            "channel C from R to R carries Boolean ordering unordered delivery unknown \
             capacity 1 overflow loss new;\nrun sequence",
            1,
        );
        assert_ne!(with_channel, flow);
        let graph = checks(&with_channel);
        let [recorded] = graph
            .checked()
            .protocol("Flow")
            .expect("the checked protocol")
            .channels()
        else {
            panic!("one channel");
        };
        assert_eq!(
            recorded.overflow(),
            ChannelOverflow::Loss(LossSelector::New)
        );
        assert_eq!(recorded.delivery(), ChannelDelivery::Unknown);
    }
}
