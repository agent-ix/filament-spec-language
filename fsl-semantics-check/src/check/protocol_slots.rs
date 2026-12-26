// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-218 "Scopes" and "Choice and repeat decisions": the S3 check of every
//! expression slot of a protocol's `run` tree and `finish` -- each node's
//! body, each `check` condition, each `choice`'s and `repeat`'s `visible`
//! entries and guards and each `repeat`'s loop proof -- over the binders
//! readable at it, and of each `choice`'s partition. The clause's own
//! `terminal when` predicate (FR-211) is checked the same way, over the
//! `over` input and, under `on origin`, the protocol captures; so is each
//! end of an event node's `related by` clauses, against its relationship
//! end's type, and each replicated role's `until` predicate, over `C0` and
//! the role's own binder (FSpec FR-464 "Readable binders").
//!
//! The readable binders follow FSpec FR-466 "Binder scope": `In(n)` is
//! what a control reads at its entry and `Out(n)` what is readable after it
//! completes on every path. A sequence threads them through its children,
//! a `parallel` joined by `all` adds every branch's, a step adds its own
//! binder, and a `choice`, a `repeat` and an `await` add nothing past
//! themselves (the matched event is readable on `then` only). The root
//! reads the protocol's `over` input, its activation binder and its
//! captures, and `finish` reads `Out(root)` and its own binder.
//!
//! Each slot is typed through the one clause checker (FR-104) over the
//! binders readable there. Names of duplicate binders outside that readable
//! set are hidden from resolution while their local-slot indices stay fixed;
//! unique out-of-scope names remain resolvable for the precise S3 refusal.
//! A slot is then refused in this order: a read of model state
//! or of `over` in a slot that bars it (a `check`, a guard, a `visible`
//! entry), `ill_typed`/`operator-ineligible`; a read of a binder that is not
//! readable at the slot, `missing_declaration`/`missing-name` at every such
//! read, as FR-113 refuses an unresolved name; and, for a decision, a read
//! of a fact that is not an eligible, individually listed fact of the owner,
//! `wrong_snapshot`/`wrong-observation`. A `choice`'s guards are then proved
//! exhaustive and exclusive over its visible entries, and every other
//! Boolean subterm of a guard, as independent Booleans.

use crate::check::node_walk::NodeWalk;
use crate::check::Edge;
use filament_checked::node::NodeKind;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use filament_exact::{IllTypedCause, ValueType};

use super::exact_ops::Exact;
use filament_semantic_value::declaration::CompositeShape;
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin,
};
use filament_semantic_value::protocol::ProtocolNodeKind;
use fsl_forms::{
    ActivationForm, BinaryOperator, BinderKind, ExprNode, ExprRef, ExpressionForm,
    ProtocolDeclarationForm, ProtocolMemberForm, ReplicatedRoleForm, RoleForm, RoleLifetime,
    TerminalForm,
};
use fsl_foundation::{PopulationName, Span};
use ix_trace_rs::implements;

use super::check::{NamedScope, Scope};
use super::lookup::{step, FirstBy, RecordBinders};
use super::lowering::{protocol_location, ProtocolSite};
use super::protocol_clause::{BoundAttempt, ProtocolDraft, WrittenOwners};
use super::protocol_obligation::{
    model_state_reads, span_of, type_named_body, wraps, BodyTypingOptions, Goal,
};
use super::refusal::{
    ArmFault, CheckCause, ObservationReason, ProtocolAnchorCause, RelatedEnd, SemanticCheckRefusal,
    ShadowedDeclaration, SlotKind,
};
use super::state_clause::ClauseDeclarations;
use super::type_form::resolve_form;
use crate::family::CheckContext;
use filament_checked::construct;
use filament_checked::key::DeclarationKey;
use filament_checked::model::protocol::{
    CheckedCase, CheckedChoice, CheckedControlTree, CheckedLifetime, CheckedNodeBody,
    CheckedRepeat, CheckedReplicatedRole, CheckedScheduling, CheckedSlotBinder, CheckedSlots,
    CheckedTerminalMember, ProtocolNodeId,
};
use filament_checked::CheckedBody;

/// One `case` of a checked `choice`.
/// A `related by` clause of an event node as the slots check builds it:
/// the provider's `CheckedRelated` is published once its end bodies are final
/// and lowering has fixed its canonical position.
#[derive(Debug)]
pub(crate) struct RelatedDraft {
    pub node: ProtocolNodeId,
    pub relationship: usize,
    pub ends: [CheckedBody; 2],
    pub canonical_index: Option<usize>,
}

/// The slots of one protocol as the check builds them, and the members that
/// are checked in the same pass. [`Self::publish`] builds the provider's
/// `CheckedSlots`.
#[derive(Debug, Default)]
pub(crate) struct SlotsDraft {
    /// The protocol's `terminal` member (FR-211).
    pub terminal: CheckedTerminalMember,
    /// The protocol's `scheduling` member (FR-212).
    pub scheduling: CheckedScheduling,
    pub bodies: Vec<CheckedNodeBody>,
    pub choices: Vec<CheckedChoice>,
    pub repeats: Vec<CheckedRepeat>,
    pub roles: Vec<CheckedReplicatedRole>,
    pub related: Vec<RelatedDraft>,
    /// For each binder, the nodes that read it, in `binders` order.
    pub readers: Vec<(String, Vec<ProtocolNodeId>)>,
    /// The protocol's binders, in slot order.
    pub binders: Vec<CheckedSlotBinder>,
    pub entries: BTreeMap<ProtocolNodeId, BTreeSet<usize>>,
    pub root_out: BTreeSet<usize>,
    pub(crate) formed_units: filament_semantic_value::quantity::UnitTable,
}

impl SlotsDraft {
    /// The provider slots with the `terminal` and `scheduling` members and
    /// the units the bodies formed.
    pub(crate) fn publish(
        self,
    ) -> (
        CheckedSlots,
        CheckedTerminalMember,
        CheckedScheduling,
        filament_semantic_value::quantity::UnitTable,
    ) {
        let Self {
            terminal,
            scheduling,
            bodies,
            choices,
            repeats,
            roles,
            related,
            readers,
            binders,
            entries,
            root_out,
            formed_units,
        } = self;
        let related = related
            .into_iter()
            .map(|related| {
                construct::checked_related(
                    related.node,
                    related.relationship,
                    related.ends,
                    related.canonical_index,
                )
            })
            .collect();
        let scopes = construct::checked_slot_scopes(binders, readers, entries, root_out);
        let slots = construct::checked_slots(bodies, choices, repeats, roles, related, scopes);
        (slots, terminal, scheduling, formed_units)
    }
}

/// What [`check`] found.
pub(crate) enum Slots {
    /// Every slot checked, with the package's running node total.
    Checked(Box<SlotsDraft>, u64),
    /// Refusals, in source order.
    Refused(Vec<SemanticCheckRefusal>),
    /// A binder's declared type did not resolve: `protocol_clause::content`
    /// refuses it, so there is nothing to add.
    Unresolved,
}

/// Who declares a binder the `run` tree can read.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum BinderOrigin {
    /// The protocol's `over` input.
    Input,
    /// The `activation on each` binder.
    Activation,
    /// A protocol capture.
    Capture,
    /// The record binder of this node.
    Node(usize),
}

struct Binder {
    name: String,
    value_type: ValueType,
    origin: BinderOrigin,
    /// FR-218 "Attempts": for an attempt binder whose declared type is not
    /// its operation's result type, that result type (`None` for an
    /// operation with no result); every read of the binder is refused.
    unreadable: Option<Option<ValueType>>,
}

/// Whether a binder is a decision fact of a role (FR-218 "Choice and
/// repeat decisions", the eligibility table).
enum Eligibility {
    /// A protocol capture: every role holds it.
    Capture,
    /// The `over` input: model state, refused before this table.
    Input,
    /// Eligible for exactly this role.
    Role(String),
    /// Never eligible.
    Never,
}

fn refusal(cause: ProtocolAnchorCause) -> SemanticCheckRefusal {
    SemanticCheckRefusal {
        // A protocol has no expression tree for a `Location` path to walk;
        // `region::DeclarationRegions::refusal_region` reads the cause's own
        // span.
        location: Location::root(Origin::Expression),
        cause: Box::new(CheckCause::ProtocolAnchor(Edge::new(cause))),
    }
}

fn binder_span(
    protocol: &ProtocolDeclarationForm,
    records: &RecordBinders<'_>,
    binder: &Binder,
) -> Option<Span> {
    match binder.origin {
        BinderOrigin::Input => protocol
            .binders
            .iter()
            .find(|form| form.kind == BinderKind::Input)
            .map(|form| form.name.span),
        BinderOrigin::Activation => protocol
            .binders
            .iter()
            .find(|form| form.kind == BinderKind::ActivationParameter)
            .map(|form| form.name.span),
        BinderOrigin::Capture => protocol
            .captures
            .iter()
            .find(|capture| capture.parameter.name.name == binder.name)
            .map(|capture| capture.parameter.name.span),
        BinderOrigin::Node(node) => records.of(protocol, node).map(|form| form.name.span),
    }
}

/// What holds a slot: a node of the `run` tree or `finish`, whose reads
/// are recorded as that node's, or the protocol clause itself (its
/// `terminal when` predicate), which no node reads for.
#[derive(Clone, Copy)]
enum SlotOwner {
    /// The node of this index.
    Node(usize),
    /// The protocol clause.
    Clause,
    /// The role of this index: its `until` predicate, read over `C0` and
    /// the role's own binder only (FSpec FR-464 stage `role-lifetime`).
    Role(usize),
}

/// One slot to check: what holds it, which slot, its form, its goal, the
/// binders readable at it and whether it bars model state.
struct Slot<'s> {
    owner: SlotOwner,
    kind: SlotKind,
    form: &'s ExpressionForm,
    goal: Goal<'s>,
    readable: &'s BTreeSet<usize>,
    bars_model_state: bool,
}

struct Checker<'c, 'a> {
    protocol: &'c ProtocolDeclarationForm,
    declarations: &'c ClauseDeclarations<'a>,
    binders: Vec<Binder>,
    bound: Vec<(String, ValueType)>,
    nodes: u64,
    readers: Vec<BTreeSet<usize>>,
    refusals: Vec<(Span, SemanticCheckRefusal)>,
    /// The number of `C0` binders: the `over` input, the activation binder
    /// and the protocol captures, the first entries of `binders`.
    roots: usize,
    /// Each replicated role's own binder, by role index: its name and
    /// `Reference` to the role's object type.
    role_binders: BTreeMap<usize, (String, ValueType)>,
    formed_units: filament_semantic_value::quantity::UnitTable,
    profile: Option<&'c str>,
    forms: Forms<'c>,
}

/// The protocol's forms, and the unit's profile selections, by what a slot
/// reads each by.
struct Forms<'c> {
    /// The attempts written `recommend`, by declaration.
    recommended: FirstBy<usize, &'c fsl_forms::AttemptForm>,
    channels: FirstBy<&'c str, &'c fsl_forms::ChannelForm>,
    /// Each `choice` case, by its guard's address.
    cases: FirstBy<*const ExpressionForm, &'c fsl_forms::ChoiceCaseForm>,
    checks: FirstBy<usize, &'c fsl_forms::CheckForm>,
    profiles: FirstBy<&'c str, &'c fsl_foundation::selection::AuthoredProfileSelection>,
}

impl<'c> Forms<'c> {
    fn new(
        protocol: &'c ProtocolDeclarationForm,
        profiles: &'c [fsl_foundation::selection::AuthoredProfileSelection],
    ) -> Self {
        Self {
            recommended: FirstBy::new(
                protocol.attempts.iter().filter(|form| form.recommendation),
                |form| form.declaration,
            ),
            channels: FirstBy::new(&protocol.channels, |channel| channel.name.name.as_str()),
            cases: FirstBy::new(
                protocol.choices.iter().flat_map(|choice| &choice.cases),
                |case| std::ptr::from_ref(&case.guard),
            ),
            checks: FirstBy::new(&protocol.checks, |check| check.declaration),
            profiles: FirstBy::new(profiles, |selection| selection.selection.alias.as_str()),
        }
    }
}

impl Checker<'_, '_> {
    fn name(&self, node: usize) -> String {
        self.protocol
            .declarations
            .get(node)
            .map(|declaration| declaration.name.name.clone())
            .unwrap_or_default()
    }

    fn refuse(&mut self, cause: ProtocolAnchorCause) {
        self.refusals.push((cause.span(), refusal(cause)));
    }

    /// The refusal of a stop of the stage bounds, located at the protocol.
    fn stopped(&mut self, stop: &filament_exact::Stop) {
        let location = protocol_location(&self.protocol.name.name, ProtocolSite::Declaration);
        self.refusals.push((
            self.protocol.name.span,
            crate::check::stage_exec::stop_refusal(&location, stop),
        ));
    }

    /// `value_type` copied under `exact`; a stop is refused and `None`.
    fn copy(&mut self, value_type: &ValueType, exact: Exact<'_>) -> Option<ValueType> {
        match value_type.checked_copy(exact.bounds(), exact.storage()) {
            Ok(copied) => Some(copied),
            Err(stop) => {
                self.stopped(&stop);
                None
            }
        }
    }

    /// `binders` copied under `exact`; a stop is refused and `None`.
    fn copy_bound<'b>(
        &mut self,
        binders: impl Iterator<Item = &'b (String, ValueType)>,
        exact: Exact<'_>,
    ) -> Option<Vec<(String, ValueType)>> {
        let mut copied = Vec::new();
        for (name, value_type) in binders {
            copied.push((name.clone(), self.copy(value_type, exact)?));
        }
        Some(copied)
    }

    /// Hide duplicate protocol names that are outside this slot's readable
    /// set without changing binder indices used by checked bodies. If none
    /// of a duplicate group is readable, preserve one name so the later
    /// out-of-scope check reports `missing-name` at the read.
    fn scoped_bound(
        &mut self,
        readable: &BTreeSet<usize>,
        exact: Exact<'_>,
    ) -> Option<Vec<(String, ValueType)>> {
        let bound = std::mem::take(&mut self.bound);
        let copied = self.copy_bound(bound.iter(), exact);
        let mut groups: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
        for (index, (name, _)) in bound.iter().enumerate() {
            groups.entry(name).or_default().push(index);
        }
        let Some(mut scoped) = copied else {
            self.bound = bound;
            return None;
        };
        for indices in groups.values().filter(|indices| indices.len() > 1) {
            let visible: Vec<usize> = indices
                .iter()
                .copied()
                .filter(|index| readable.contains(index))
                .collect();
            if visible.len() > 1 {
                // An active-scope collision is rejected by the binder check;
                // retain both names here so typing cannot conceal it.
                continue;
            }
            let retained = visible
                .first()
                .copied()
                .or_else(|| indices.first().copied());
            for index in indices
                .iter()
                .copied()
                .filter(|index| Some(*index) != retained)
            {
                scoped[index].0 = format!("\0inactive-protocol-binder-{index}");
            }
        }
        drop(groups);
        self.bound = bound;
        Some(scoped)
    }

    /// `slot` typed over its readable binder view and checked against the
    /// slot's rules, in the order the module doc states; `None` when it refuses.
    fn slot(&mut self, slot: &Slot<'_>, cx: &mut CheckContext<'_, Scope>) -> Option<CheckedBody> {
        self.named_slot(slot, cx).map(|(body, _)| body)
    }

    /// [`Self::slot`], with the name each slot of the body is bound under,
    /// which lowering keys each binder the body introduces by (FR-093).
    fn named_slot(
        &mut self,
        slot: &Slot<'_>,
        cx: &mut CheckContext<'_, Scope>,
    ) -> Option<(CheckedBody, Vec<String>)> {
        let node_name = match slot.owner {
            SlotOwner::Node(node) => self.name(node),
            SlotOwner::Clause => self.protocol.name.name.clone(),
            SlotOwner::Role(role) => self
                .protocol
                .roles
                .get(role)
                .map(|role| role.name.name.clone())
                .unwrap_or_default(),
        };
        // A role's `until` is typed over `C0` and the role's binder alone,
        // so every name it binds is readable there. A send constraint may
        // also name the model's populations; barred slots need the same
        // resolution so `model_state_reads` can report their required S3
        // refusal at the operation.
        let role_bound: Option<Vec<(String, ValueType)>> = match slot.owner {
            SlotOwner::Role(role) => {
                let bound = std::mem::take(&mut self.bound);
                let role_binders = std::mem::take(&mut self.role_binders);
                let copied = self.copy_bound(
                    bound
                        .iter()
                        .take(self.roots)
                        .chain(role_binders.get(&role)),
                    cx.exact(),
                );
                self.bound = bound;
                self.role_binders = role_binders;
                Some(copied?)
            }
            SlotOwner::Node(_) | SlotOwner::Clause => None,
        };
        let mut nodes = self.nodes;
        // The `finish` constraint and a role's `until` term are lowered into
        // their own node, so each tree is rooted at that node's own site
        // (FR-096); every other slot keeps the clause location.
        let site_location = match slot.owner {
            SlotOwner::Clause if slot.kind == SlotKind::Terminal => Some(protocol_location(
                &self.protocol.name.name,
                ProtocolSite::TerminalBody,
            )),
            SlotOwner::Node(node) => self
                .protocol
                .declarations
                .get(node)
                .and_then(|declaration| {
                    if declaration.kind == ProtocolNodeKind::Finish {
                        return Some(protocol_location(
                            &self.protocol.name.name,
                            ProtocolSite::FinishBody(&declaration.name.name),
                        ));
                    }
                    // A control's constraint or condition is lowered into the
                    // control's own node, so its tree is rooted at that
                    // control's body site (FR-096); a decision slot of a
                    // `choice` or `repeat` at its own site, told apart by its
                    // span.
                    let path: Vec<String> = self
                        .protocol
                        .scope_names(declaration.scope)
                        .into_iter()
                        .map(|scope| scope.name.clone())
                        .chain(std::iter::once(declaration.name.name.clone()))
                        .collect();
                    match slot.kind {
                        SlotKind::Constraint | SlotKind::Condition => Some(protocol_location(
                            &self.protocol.name.name,
                            ProtocolSite::ControlBody(&path),
                        )),
                        SlotKind::Guard if declaration.kind == ProtocolNodeKind::Choice => {
                            // A case guard is named by its case's label, not
                            // its span, so equal guards stay apart
                            // (FSpec FR-322-AC-388).
                            self.forms
                                .cases
                                .get(&std::ptr::from_ref(slot.form))
                                .map(|case| {
                                    protocol_location(
                                        &self.protocol.name.name,
                                        ProtocolSite::CaseGuard(&path, &case.name.name),
                                    )
                                })
                        }
                        SlotKind::Visible
                        | SlotKind::Guard
                        | SlotKind::Invariant
                        | SlotKind::Variant => decision_span(slot.form).map(|span| {
                            protocol_location(
                                &self.protocol.name.name,
                                ProtocolSite::Decision(&path, span),
                            )
                        }),
                        SlotKind::RelatedEnd => decision_span(slot.form).map(|span| {
                            protocol_location(
                                &self.protocol.name.name,
                                ProtocolSite::Related(&path, span),
                            )
                        }),
                        SlotKind::Finish | SlotKind::Terminal | SlotKind::Lifetime => None,
                    }
                }),
            SlotOwner::Role(role) => self.protocol.roles.get(role).map(|role| {
                protocol_location(
                    &self.protocol.name.name,
                    ProtocolSite::RoleUntil(&role.name.name),
                )
            }),
            SlotOwner::Clause => None,
        };
        let declarations = ClauseDeclarations {
            location: site_location.as_ref().unwrap_or(self.declarations.location),
            ..*self.declarations
        };
        // A role's `until` reads model state as a state clause does, so its
        // population positions name the unit's populations (FR-208, FR-391).
        // FR-883 permits population reads in event, send and finish
        // constraints, as well as `terminal when`; barred slots resolve the
        // names too, so their S3 refusal can point at the actual read.
        let names_model_populations = slot.bars_model_state
            || match slot.owner {
                SlotOwner::Clause => slot.kind == SlotKind::Terminal,
                SlotOwner::Node(node) => {
                    self.protocol
                        .declarations
                        .get(node)
                        .is_some_and(|declaration| {
                            matches!(
                                declaration.kind,
                                ProtocolNodeKind::Event
                                    | ProtocolNodeKind::Send
                                    | ProtocolNodeKind::Finish
                            )
                        })
                }
                SlotOwner::Role(_) => false,
            };
        let named = (role_bound.is_some() || names_model_populations).then(|| {
            NamedScope::of(
                self.declarations.models,
                self.declarations.scope,
                self.declarations.unit,
            )
        });
        let scoped_bound = match role_bound {
            None => Some(self.scoped_bound(slot.readable, cx.exact())?),
            Some(_) => None,
        };
        let bound = scoped_bound
            .as_deref()
            .or(role_bound.as_deref())
            .unwrap_or(&self.bound);
        if let (Some(query), Some(profile), Some(span)) = (
            self.declarations.scope.authoring.as_ref().filter(|query| {
                self.declarations
                    .unit
                    .is_none_or(|owner| owner == query.source().reference())
            }),
            self.profile,
            slot.form.spans.at(&[]),
        ) {
            let mut profile = profile;
            if slot.kind == SlotKind::Condition {
                if let SlotOwner::Node(node) = slot.owner {
                    if let Some(check) = query
                        .admit_source_work()
                        .then(|| self.forms.checks.get(&node))
                        .flatten()
                    {
                        if let Some(selected) = query
                            .admit_source_work()
                            .then(|| self.forms.profiles.get(check.using.alias.as_str()))
                            .flatten()
                        {
                            profile = &selected.selection.identity;
                        }
                    }
                }
            }
            let canonical = protocol_location(&self.protocol.name.name, ProtocolSite::Declaration);
            let reads: Box<dyn Iterator<Item = (usize, crate::check::claims::BinderSite)> + '_> =
                if let SlotOwner::Role(index) = slot.owner {
                    let role = self.protocol.roles.get(index);
                    Box::new(
                        (0..self.roots)
                            .map(|index| {
                                (
                                    index,
                                    crate::check::authoring::binding_site(&canonical, index),
                                )
                            })
                            .chain(role.map(|role| {
                                let at = protocol_location(
                                    &self.protocol.name.name,
                                    ProtocolSite::Role(&role.name.name),
                                );
                                (
                                    self.roots,
                                    crate::check::authoring::binding_site(&at, self.roots),
                                )
                            })),
                    )
                } else {
                    Box::new(
                        slot.readable
                            .iter()
                            .copied()
                            .filter(|index| {
                                self.binders
                                    .get(*index)
                                    .is_some_and(|binder| binder.unreadable.is_none())
                            })
                            .map(|index| {
                                (
                                    index,
                                    crate::check::authoring::binding_site(&canonical, index),
                                )
                            }),
                    )
                };
            query.protocol_scope(declarations.location, span, profile, reads);
        }
        let typed = type_named_body(
            slot.form,
            bound,
            slot.goal,
            &declarations,
            BodyTypingOptions {
                named,
                protocol_capture_definedness: false,
            },
            &mut nodes,
            cx,
        );
        self.nodes = nodes;
        let (body, mut slot_names, formed_units) = match typed {
            Ok(named) => named,
            Err(SemanticCheckRefusal { location, cause }) => {
                let span = span_of(slot.form, &location);
                if wraps(&cause) && cause.cause().is_some() {
                    self.refuse(ProtocolAnchorCause::SlotClause {
                        node: node_name,
                        slot: slot.kind,
                        cause: Box::new(*cause),
                        span,
                    });
                } else if let CheckCause::MissingSegment {
                    name,
                    offset,
                    span: None,
                } = cause.as_ref()
                {
                    // A population name that names nothing keeps its own
                    // cause, located at its second segment through the
                    // name's own span in the slot (FR-391 "Resolution"); a
                    // name with no span of its own, or one too short for the
                    // segment, stays located by its location alone.
                    let named = slot
                        .form
                        .spans
                        .span_at(&location)
                        .filter(|named| named.start.saturating_add(*offset) < named.end);
                    let cause = CheckCause::MissingSegment {
                        name: name.clone(),
                        offset: *offset,
                        span: named,
                    };
                    self.refusals.push((
                        span,
                        SemanticCheckRefusal {
                            location,
                            cause: Box::new(cause),
                        },
                    ));
                } else {
                    // A reached limit, a cancellation or a fault keeps its
                    // own cause.
                    self.refusals
                        .push((span, SemanticCheckRefusal { location, cause }));
                }
                return None;
            }
        };
        if role_bound.is_none() {
            for (name, binder) in slot_names.iter_mut().zip(&self.binders) {
                *name = binder.name.clone();
            }
        }
        self.formed_units.append(formed_units);
        if slot.bars_model_state {
            let input = self.binders.iter().position(|binder| {
                binder.origin == BinderOrigin::Input
                    && matches!(binder.value_type, ValueType::Reference(_))
            });
            let reads = model_state_reads(&body, slot.form, input);
            if !reads.is_empty() {
                for span in reads {
                    self.refuse(ProtocolAnchorCause::SlotModelState {
                        node: node_name.clone(),
                        slot: slot.kind,
                        span,
                    });
                }
                return None;
            }
        }
        if role_bound.is_some() {
            return Some((body, slot_names));
        }
        let mut out_of_scope = Vec::new();
        let mut unreadable = Vec::new();
        let mut read = BTreeSet::new();
        for checked in body.root().descendants() {
            let NodeKind::Local(local) = checked.kind() else {
                continue;
            };
            let Some(binder) = self.binders.get(*local) else {
                // A `let` or quantifier local of the slot itself.
                continue;
            };
            if !slot.readable.contains(local) {
                out_of_scope.push((binder.name.clone(), span_of(slot.form, checked.location())));
            } else if let Some(expected) = &binder.unreadable {
                // FR-218-AC-44: no value of the binder's type exists in the
                // record, so the read is refused there.
                let exact = cx.exact();
                let copy = |value_type: &ValueType| {
                    value_type.checked_copy(exact.bounds(), exact.storage())
                };
                let copied = expected
                    .as_ref()
                    .map(copy)
                    .transpose()
                    .and_then(|expected| Ok((expected, copy(&binder.value_type)?)));
                let (expected, actual) = match copied {
                    Ok(copied) => copied,
                    Err(stop) => {
                        self.stopped(&stop);
                        return None;
                    }
                };
                unreadable.push(ProtocolAnchorCause::AttemptBinderRead {
                    binder: binder.name.clone(),
                    expected_result: expected.map(Box::new),
                    actual_result: Box::new(actual),
                    span: span_of(slot.form, checked.location()),
                });
            } else {
                read.insert(*local);
            }
        }
        if !out_of_scope.is_empty() {
            for (name, span) in out_of_scope {
                self.refuse(ProtocolAnchorCause::SlotClause {
                    node: node_name.clone(),
                    slot: slot.kind,
                    cause: Box::new(CheckCause::MissingName(name)),
                    span,
                });
            }
            return None;
        }
        if !unreadable.is_empty() {
            for cause in unreadable {
                self.refuse(cause);
            }
            return None;
        }
        if let SlotOwner::Node(node) = slot.owner {
            for local in read {
                if let Some(readers) = self.readers.get_mut(local) {
                    readers.insert(node);
                }
            }
        }
        Some((body, slot_names))
    }

    /// Whether the binder `name` is a decision fact of a role.
    fn eligibility(&self, name: &str, readable: &BTreeSet<usize>) -> Option<Eligibility> {
        let binder = readable
            .iter()
            .rev()
            .filter_map(|index| self.binders.get(*index))
            .find(|binder| binder.name == name)?;
        Some(match binder.origin {
            BinderOrigin::Input => Eligibility::Input,
            BinderOrigin::Capture => Eligibility::Capture,
            BinderOrigin::Activation => Eligibility::Never,
            BinderOrigin::Node(node) => {
                let declaration = self.protocol.declarations.get(node)?;
                match declaration.kind {
                    ProtocolNodeKind::Receive => {
                        let via = declaration.channel.as_ref()?;
                        let channel = self.forms.channels.get(via.name.as_str())?;
                        Eligibility::Role(channel.to.name.clone())
                    }
                    ProtocolNodeKind::Event if self.forms.recommended.get(&node).is_some() => {
                        Eligibility::Never
                    }
                    ProtocolNodeKind::Attempt | ProtocolNodeKind::Event => {
                        Eligibility::Role(declaration.role.as_ref()?.name.clone())
                    }
                    ProtocolNodeKind::Send
                    | ProtocolNodeKind::Effect
                    | ProtocolNodeKind::Commit
                    | ProtocolNodeKind::Finish
                    | ProtocolNodeKind::CompensateTemplate
                    | ProtocolNodeKind::Sequence
                    | ProtocolNodeKind::Choice
                    | ProtocolNodeKind::Parallel
                    | ProtocolNodeKind::Repeat
                    | ProtocolNodeKind::Branch
                    | ProtocolNodeKind::Case
                    | ProtocolNodeKind::Await
                    | ProtocolNodeKind::Check
                    | ProtocolNodeKind::Fence => Eligibility::Never,
                }
            }
        })
    }

    /// FR-218-AC-34: a visible entry is itself an expression, not a literal
    /// or a protocol capture read. The S3 checked terms are the source of
    /// truth for this distinction: a literal has a literal root, while a
    /// capture read is a local whose binder origin is `Capture`.
    fn expression_entries(
        &mut self,
        node: usize,
        authored: &[ExpressionForm],
        checked: &[Option<CheckedBody>],
    ) -> bool {
        let before = self.refusals.len();
        for (form, body) in authored.iter().zip(checked) {
            let Some(body) = body else {
                continue;
            };
            let is_bare_literal = matches!(body.root().kind(), NodeKind::Literal(_));
            let is_bare_capture = matches!(
                body.root().kind(),
                NodeKind::Local(local)
                    if self
                        .binders
                        .get(*local)
                        .is_some_and(|binder| binder.origin == BinderOrigin::Capture)
            );
            if is_bare_literal || is_bare_capture {
                let span = span_of(form, &Location::root(Origin::Expression));
                self.refuse(ProtocolAnchorCause::SlotClause {
                    node: self.name(node),
                    slot: SlotKind::Visible,
                    cause: Box::new(CheckCause::IllTyped(IllTypedCause::OperatorIneligible)),
                    span,
                });
            }
        }
        self.refusals.len() == before
    }

    /// FR-218 "Choice and repeat decisions": every binder read of a
    /// `visible` entry reads an eligible binder of `owner`, and every guard
    /// read of that role names a binder field listed individually in
    /// `visible`. Returns whether every read is admitted.
    fn facts(
        &mut self,
        node: usize,
        owner: &str,
        visible: &[ExpressionForm],
        guards: &[&ExpressionForm],
        readable: &BTreeSet<usize>,
    ) -> bool {
        let before = self.refusals.len();
        let listed: BTreeSet<(String, Option<String>)> = visible
            .iter()
            .filter_map(|entry| decision_fact(entry.expression.root()))
            .collect();
        for entry in visible {
            for (binder, field, span) in binder_reads(entry) {
                let reason = match self.eligibility(&binder, readable) {
                    Some(Eligibility::Role(role)) if role == owner => continue,
                    Some(Eligibility::Role(_)) => ObservationReason::OtherRole,
                    Some(Eligibility::Never) => ObservationReason::IneligibleKind,
                    Some(Eligibility::Capture | Eligibility::Input) | None => continue,
                };
                self.observation(node, owner, binder, field, reason, span);
            }
        }
        for guard in guards {
            for (binder, field, span) in binder_reads(guard) {
                let reason = match self.eligibility(&binder, readable) {
                    Some(Eligibility::Role(role)) if role == owner => {
                        if listed.contains(&(binder.clone(), field.clone())) {
                            continue;
                        }
                        ObservationReason::Unlisted
                    }
                    Some(Eligibility::Role(_)) => ObservationReason::OtherRole,
                    Some(Eligibility::Never) => ObservationReason::IneligibleKind,
                    Some(Eligibility::Capture | Eligibility::Input) | None => continue,
                };
                self.observation(node, owner, binder, field, reason, span);
            }
        }
        self.refusals.len() == before
    }

    fn observation(
        &mut self,
        node: usize,
        owner: &str,
        binder: String,
        field: Option<String>,
        reason: ObservationReason,
        span: Span,
    ) {
        self.refuse(ProtocolAnchorCause::WrongObservation {
            node: self.name(node),
            owner: owner.to_owned(),
            binder,
            field,
            reason,
            span,
        });
    }
}

/// Every read of a binder in `form`, outermost first, as (binder, field,
/// span): a `b.f` field read with its field, a read of `b` as a whole with
/// none. Any name is reported; the caller classifies it.
fn binder_reads(form: &ExpressionForm) -> Vec<(String, Option<String>, Span)> {
    let span = |path: &[usize]| form.spans.at(path).unwrap_or(Span { start: 0, end: 0 });
    let mut reads = Vec::new();
    let mut pending: Vec<(ExprRef<'_>, Vec<usize>)> = vec![(form.expression.root(), Vec::new())];
    while let Some((node, path)) = pending.pop() {
        match node.node() {
            ExprNode::Name(name) => reads.push((name.name.clone(), None, span(&path))),
            ExprNode::Field { operand, field, .. } => {
                if let ExprNode::Name(name) = node.at(*operand).node() {
                    reads.push((name.name.clone(), Some(field.clone()), span(&path)));
                    continue;
                }
                push_children(&mut pending, node, &path);
            }
            _ => push_children(&mut pending, node, &path),
        }
    }
    reads.sort_by_key(|(_, _, span)| span.start);
    reads
}

fn push_children<'e>(
    pending: &mut Vec<(ExprRef<'e>, Vec<usize>)>,
    node: ExprRef<'e>,
    path: &[usize],
) {
    for (index, child) in node.children().into_iter().enumerate().rev() {
        let mut child_path = path.to_vec();
        child_path.push(index);
        pending.push((child, child_path));
    }
}

/// The Boolean value of `form` under one valuation of `atoms`: a subterm
/// that is one of `atoms` takes its value, `true`, `false`, `not`, `and`,
/// `or` and `implies` are evaluated, and any other subterm is looked up in
/// `atoms` too (the caller lists every one). `None` only for a subterm
/// missing from `atoms`.
fn evaluate<'a>(
    form: &'a ExpressionForm,
    atom_indices: &HashMap<fsl_forms::ExprId, usize>,
    valuation: &[bool],
    scratch: &mut EvaluationScratch<'a>,
) -> Option<bool> {
    // Use a reusable explicit stack and short-circuit Boolean connectives;
    // one proof valuation must not allocate storage proportional to the
    // checked guard tree or visit a decisive connective's unused operand.
    scratch.values.clear();
    scratch.stack.clear();
    scratch
        .stack
        .push(EvaluationFrame::Visit(form.expression.root()));
    while let Some(frame) = scratch.stack.pop() {
        match frame {
            EvaluationFrame::Visit(node) => {
                if let Some(atom) = atom_indices.get(&node.id()) {
                    scratch.values.push((node.id(), *valuation.get(*atom)?));
                    continue;
                }
                match node.node() {
                    ExprNode::Boolean(value) => scratch.values.push((node.id(), *value)),
                    ExprNode::Not(_) => {
                        let operand = *node.children().first()?;
                        scratch.stack.push(EvaluationFrame::AfterNot {
                            parent: node.id(),
                            operand: operand.id(),
                        });
                        scratch.stack.push(EvaluationFrame::Visit(operand));
                    }
                    ExprNode::Binary {
                        operator:
                            operator @ (BinaryOperator::And
                            | BinaryOperator::Or
                            | BinaryOperator::Implies),
                        ..
                    } => {
                        let children = node.children();
                        let left = *children.first()?;
                        let right = *children.get(1)?;
                        scratch.stack.push(EvaluationFrame::AfterLeft {
                            parent: node.id(),
                            operator: *operator,
                            left: left.id(),
                            right,
                        });
                        scratch.stack.push(EvaluationFrame::Visit(left));
                    }
                    _ => return None,
                }
            }
            EvaluationFrame::AfterNot { parent, operand } => {
                scratch
                    .values
                    .push((parent, !value_of(&scratch.values, operand)?));
            }
            EvaluationFrame::AfterLeft {
                parent,
                operator,
                left,
                right,
            } => {
                let left_value = value_of(&scratch.values, left)?;
                let short_circuit = match operator {
                    BinaryOperator::And if !left_value => Some(false),
                    BinaryOperator::Or if left_value => Some(true),
                    BinaryOperator::Implies if !left_value => Some(true),
                    _ => None,
                };
                if let Some(value) = short_circuit {
                    scratch.values.push((parent, value));
                } else {
                    scratch.stack.push(EvaluationFrame::AfterRight {
                        parent,
                        operator,
                        left: left_value,
                        right: right.id(),
                    });
                    scratch.stack.push(EvaluationFrame::Visit(right));
                }
            }
            EvaluationFrame::AfterRight {
                parent,
                operator,
                left,
                right,
            } => {
                let right = value_of(&scratch.values, right)?;
                let value = match operator {
                    BinaryOperator::And => left && right,
                    BinaryOperator::Or => left || right,
                    BinaryOperator::Implies => !left || right,
                    _ => return None,
                };
                scratch.values.push((parent, value));
            }
        }
    }
    value_of(&scratch.values, form.expression.root_id())
}

enum EvaluationFrame<'a> {
    Visit(ExprRef<'a>),
    AfterNot {
        parent: fsl_forms::ExprId,
        operand: fsl_forms::ExprId,
    },
    AfterLeft {
        parent: fsl_forms::ExprId,
        operator: BinaryOperator,
        left: fsl_forms::ExprId,
        right: ExprRef<'a>,
    },
    AfterRight {
        parent: fsl_forms::ExprId,
        operator: BinaryOperator,
        left: bool,
        right: fsl_forms::ExprId,
    },
}

fn value_of(values: &[(fsl_forms::ExprId, bool)], id: fsl_forms::ExprId) -> Option<bool> {
    values
        .iter()
        .rev()
        .find(|(seen, _)| *seen == id)
        .map(|(_, value)| *value)
}

#[derive(Default)]
struct EvaluationScratch<'a> {
    values: Vec<(fsl_forms::ExprId, bool)>,
    stack: Vec<EvaluationFrame<'a>>,
}

struct Atoms<'a> {
    expressions: Vec<ExprRef<'a>>,
}

/// Field and name reads identify decision facts independently of their
/// source spans. The same authored fact in a `visible` entry and a guard is
/// parsed into separate trees whose name payloads carry different spans.
fn decision_fact(node: ExprRef<'_>) -> Option<(String, Option<String>)> {
    match node.node() {
        ExprNode::Name(name) => Some((name.name.clone(), None)),
        ExprNode::Field { operand, field, .. } => {
            let ExprNode::Name(name) = node.at(*operand).node() else {
                return None;
            };
            Some((name.name.clone(), Some(field.clone())))
        }
        _ => None,
    }
}

fn same_atom(left: ExprRef<'_>, right: ExprRef<'_>) -> bool {
    match (decision_fact(left), decision_fact(right)) {
        (Some(left), Some(right)) => left == right,
        _ => left.same_tree(right),
    }
}

/// The conservative independent-atom set for these guards: each visible fact
/// is an atom, followed by every other maximal non-connective guard subterm,
/// each once in first source traversal order.
fn atoms<'f>(visible: &'f [ExpressionForm], guards: &[&'f ExpressionForm]) -> Atoms<'f> {
    let mut atoms = Atoms {
        expressions: Vec::new(),
    };
    for entry in visible {
        insert_atom(entry.expression.root(), &mut atoms);
    }
    for guard in guards {
        let mut stack = vec![guard.expression.root()];
        while let Some(node) = stack.pop() {
            if atoms.expressions.iter().any(|atom| same_atom(*atom, node)) {
                continue;
            }
            match node.node() {
                ExprNode::Boolean(_) => {}
                ExprNode::Not(_)
                | ExprNode::Binary {
                    operator: BinaryOperator::And | BinaryOperator::Or | BinaryOperator::Implies,
                    ..
                } => stack.extend(node.children()),
                _ => insert_atom(node, &mut atoms),
            }
        }
    }
    atoms
}

fn insert_atom<'a>(node: ExprRef<'a>, atoms: &mut Atoms<'a>) {
    if !atoms.expressions.iter().any(|atom| same_atom(*atom, node)) {
        atoms.expressions.push(node);
    }
}

fn atom_indices<'a>(
    form: &'a ExpressionForm,
    atoms: &Atoms<'a>,
) -> HashMap<fsl_forms::ExprId, usize> {
    let mut indices = HashMap::new();
    let mut stack = vec![form.expression.root()];
    while let Some(node) = stack.pop() {
        if let Some(index) = atoms
            .expressions
            .iter()
            .position(|atom| same_atom(*atom, node))
        {
            indices.insert(node.id(), index);
            continue;
        }
        match node.node() {
            ExprNode::Boolean(_) => {}
            ExprNode::Not(_)
            | ExprNode::Binary {
                operator: BinaryOperator::And | BinaryOperator::Or | BinaryOperator::Implies,
                ..
            } => stack.extend(node.children()),
            _ => {}
        }
    }
    indices
}

/// Checks every slot of `protocol`'s `run` tree and `finish` over the
/// readable binders of `checked`'s control tree (FR-218 "Scopes", "Choice
/// and repeat decisions").
pub(crate) fn check(
    protocol: &ProtocolDeclarationForm,
    checked: &ProtocolDraft,
    attempts: &[BoundAttempt],
    declarations: &ClauseDeclarations<'_>,
    cx: &mut CheckContext<'_, ClauseDeclarations<'_>>,
    profile: Option<&str>,
    profiles: &[fsl_foundation::selection::AuthoredProfileSelection],
) -> Slots {
    let scope = declarations.scope;
    let mut cx = cx.reborrow(scope);
    let types = scope.for_declaration(&protocol.name.name, cx.exact());
    let stopped = |stop: filament_exact::Stop| {
        Slots::Refused(vec![crate::check::stage_exec::stop_refusal(
            &protocol_location(&protocol.name.name, ProtocolSite::Declaration),
            &stop,
        )])
    };

    // Every binder the `run` tree and `finish` can read, in slot order.
    let mut binders = Vec::new();
    let mut unresolved = false;
    let mut push =
        |binders: &mut Vec<Binder>, name: &str, form, origin| match resolve_form(&types, form) {
            Ok(value_type) => binders.push(Binder {
                name: name.to_owned(),
                value_type,
                origin,
                unreadable: None,
            }),
            Err(_) => unresolved = true,
        };
    for binder in &protocol.binders {
        match binder.kind {
            BinderKind::Input => {
                push(
                    &mut binders,
                    &binder.name.name,
                    &binder.value_type,
                    BinderOrigin::Input,
                );
            }
            BinderKind::ActivationParameter => push(
                &mut binders,
                &binder.name.name,
                &binder.value_type,
                BinderOrigin::Activation,
            ),
            _ => {}
        }
    }
    for capture in &protocol.captures {
        push(
            &mut binders,
            &capture.parameter.name.name,
            &capture.parameter.value_type,
            BinderOrigin::Capture,
        );
    }
    let roots = binders.len();
    let forms = Forms::new(protocol, profiles);
    let records = RecordBinders::new(protocol);
    let bound_attempts = FirstBy::new(attempts, |attempt| attempt.declaration);
    let mut node_binder: BTreeMap<usize, usize> = BTreeMap::new();
    for (index, declaration) in protocol.declarations.iter().enumerate() {
        let has_binder = matches!(
            declaration.kind,
            ProtocolNodeKind::Send
                | ProtocolNodeKind::Receive
                | ProtocolNodeKind::Attempt
                | ProtocolNodeKind::Effect
                | ProtocolNodeKind::Event
                | ProtocolNodeKind::Commit
                | ProtocolNodeKind::Finish
        );
        if !has_binder {
            continue;
        }
        let Some(binder) = records.of(protocol, index) else {
            continue;
        };
        let before = binders.len();
        push(
            &mut binders,
            &binder.name.name,
            &binder.value_type,
            BinderOrigin::Node(index),
        );
        if let Some(pushed) = binders.get_mut(before) {
            node_binder.insert(index, before);
            // FR-218 "Attempts": any declared type is admitted; a read gets
            // the result only when the type is the operation's result type.
            if let Some(attempt) = bound_attempts.get(&index) {
                if forms.recommended.get(&index).is_some() {
                    pushed.unreadable = Some(None);
                } else {
                    let result = attempt.operation.declaration().result();
                    if result != Some(&pushed.value_type) {
                        let exact = cx.exact();
                        match result
                            .map(|result| result.checked_copy(exact.bounds(), exact.storage()))
                            .transpose()
                        {
                            Ok(result) => pushed.unreadable = Some(result),
                            Err(stop) => return stopped(stop),
                        }
                    }
                }
            }
        }
    }
    if unresolved {
        return Slots::Unresolved;
    }

    let flow = Flow::of(protocol, checked, &node_binder, (0..roots).collect());
    // A replicated role whose type is no object type is refused by
    // `protocol_clause::content` (no type) or `protocol_controls` (another
    // kind of type), so it has no binder here.
    let role_binders: BTreeMap<usize, (String, ValueType)> = protocol
        .roles
        .iter()
        .enumerate()
        .filter(|(_, role)| role.replicated.is_some())
        .filter_map(|(index, role)| {
            let object = types.object_type_named(&role.context.name)?;
            Some((
                index,
                (role.name.name.clone(), ValueType::Reference(object)),
            ))
        })
        .collect();
    if let Some(query) = declarations.scope.authoring.as_ref().filter(|query| {
        declarations
            .unit
            .is_none_or(|owner| owner == query.source().reference())
    }) {
        let canonical = protocol_location(&protocol.name.name, ProtocolSite::Declaration);
        for (index, binder) in binders.iter().enumerate() {
            if !query.admit_source_work() {
                break;
            }
            if let Some(span) = binder_span(protocol, &records, binder) {
                if let Some(profile) = profile {
                    query.direct_context(span, profile, profile);
                }
                query.definition_with(span, || {
                    crate::check::authoring::Target::Binder(crate::check::authoring::binding_site(
                        &canonical, index,
                    ))
                });
            }
        }
        for &index in role_binders.keys() {
            if !query.admit_source_work() {
                break;
            }
            let role = &protocol.roles[index];
            let at = protocol_location(&protocol.name.name, ProtocolSite::Role(&role.name.name));
            if let Some(profile) = profile {
                query.direct_context(role.name.span, profile, profile);
            }
            query.definition_with(role.name.span, || {
                crate::check::authoring::Target::Binder(crate::check::authoring::binding_site(
                    &at, roots,
                ))
            });
        }
    }
    let mut checker = Checker {
        protocol,
        profile,
        declarations,
        bound: match binders
            .iter()
            .map(|binder| {
                Ok((
                    binder.name.clone(),
                    binder
                        .value_type
                        .checked_copy(cx.exact().bounds(), cx.exact().storage())?,
                ))
            })
            .collect::<Result<Vec<_>, filament_exact::Stop>>()
        {
            Ok(bound) => bound,
            Err(stop) => return stopped(stop),
        },
        readers: vec![BTreeSet::new(); binders.len()],
        binders,
        nodes: declarations.nodes_used,
        refusals: Vec::new(),
        roots,
        role_binders,
        formed_units: filament_semantic_value::quantity::UnitTable::default(),
        forms,
    };
    // Flow may keep a sequence child's binder active at a later sibling,
    // and finish reads the root's output. Reject those active collisions
    // even when their declaration scopes are not lexical ancestors.
    for (node, binder_index) in &node_binder {
        let Some(current) = checker.binders.get(*binder_index) else {
            continue;
        };
        let Some(current_span) = records.of(protocol, *node).map(|form| form.name.span) else {
            continue;
        };
        let declaration = protocol.declarations.get(*node);
        let active = if declaration.is_some_and(|form| form.kind == ProtocolNodeKind::Finish) {
            &flow.root_out
        } else {
            &flow.input(*node)
        };
        let conflict = active
            .iter()
            .filter_map(|index| checker.binders.get(*index).map(|binder| (*index, binder)))
            .find(|(_, earlier)| earlier.name == current.name)
            .and_then(|(index, earlier)| {
                binder_span(protocol, &records, earlier).map(|span| (index, span))
            });
        if let Some((_index, shadowed)) = conflict {
            checker.refuse(ProtocolAnchorCause::Shadow {
                name: current.name.clone(),
                shadowed: ShadowedDeclaration::Binder(shadowed),
                span: current_span,
            });
        }
    }
    if !checker.refusals.is_empty() {
        checker
            .refusals
            .sort_by_key(|(span, _)| (span.start, span.end));
        return Slots::Refused(
            checker
                .refusals
                .into_iter()
                .map(|(_, refusal)| refusal)
                .collect(),
        );
    }
    let mut slots = SlotsDraft::default();

    // Node bodies: an event node's constraint, a `check`'s condition and
    // the `finish` constraint.
    for body in &protocol.bodies {
        let node = body.owner;
        let Some(declaration) = protocol.declarations.get(node) else {
            continue;
        };
        let readable = match declaration.kind {
            ProtocolNodeKind::Finish => {
                let mut readable = flow.root_out.clone();
                readable.extend(node_binder.get(&node));
                readable
            }
            _ => {
                let mut readable = flow.input(node);
                if declaration.kind != ProtocolNodeKind::Check {
                    readable.extend(node_binder.get(&node));
                }
                readable
            }
        };
        let (kind, bars_model_state) = match declaration.kind {
            ProtocolNodeKind::Check => (SlotKind::Condition, true),
            ProtocolNodeKind::Finish => (SlotKind::Finish, false),
            _ => (SlotKind::Constraint, false),
        };
        let slot = Slot {
            owner: SlotOwner::Node(node),
            kind,
            form: &body.expression,
            goal: Goal::Boolean,
            readable: &readable,
            bars_model_state,
        };
        if let Some((checked_body, slot_names)) = checker.named_slot(&slot, &mut cx) {
            slots.bodies.push(construct::checked_node_body(
                ProtocolNodeId::new(node),
                checked_body,
                slot_names,
            ));
        }
    }

    // FR-218 "Relationships": each `related by r (a, b)` clause of an
    // event node, checked independently. Each end is a value over the
    // binders readable at the node and the `over` input, of its
    // relationship end's type.
    let declared = FirstBy::new(&protocol.relationships, |form| form.name.name.as_str());
    let resolved = FirstBy::new(checked.relationships.iter().enumerate(), |(_, checked)| {
        checked.name()
    });
    for (node, declaration) in protocol.declarations.iter().enumerate() {
        for related in &declaration.related {
            let name = &related.relationship;
            if declared.get(name.name.as_str()).is_none() {
                checker.refuse(ProtocolAnchorCause::MissingRelated {
                    node: declaration.name.name.clone(),
                    name: name.name.clone(),
                    span: name.span,
                });
                continue;
            }
            // A declared relationship that did not resolve is refused by
            // `protocol_relationship`, so the package does not compile.
            let Some((relationship, checked_relationship)) = resolved.get(name.name.as_str())
            else {
                continue;
            };
            if checked_relationship.connection().is_some() {
                checker.refuse(ProtocolAnchorCause::RelatedConnection {
                    name: name.name.clone(),
                    message:
                        "a connection relates ports, not values; bind it to a channel with via",
                    span: name.span,
                });
                continue;
            }
            let mut readable = flow.input(node);
            readable.extend(node_binder.get(&node));
            let mut ends = Vec::with_capacity(2);
            for ((form, expected), end) in related
                .ends
                .iter()
                .zip(checked_relationship.ends())
                .zip([RelatedEnd::First, RelatedEnd::Second])
            {
                let Some(body) = checker.slot(
                    &Slot {
                        owner: SlotOwner::Node(node),
                        kind: SlotKind::RelatedEnd,
                        form,
                        goal: Goal::Infer,
                        readable: &readable,
                        bars_model_state: false,
                    },
                    &mut cx,
                ) else {
                    continue;
                };
                let actual = body.root().value_type();
                if actual != expected {
                    let (Some(expected), Some(actual)) = (
                        checker.copy(expected, cx.exact()),
                        checker.copy(actual, cx.exact()),
                    ) else {
                        continue;
                    };
                    checker.refuse(ProtocolAnchorCause::RelatedEnd {
                        relationship: name.name.clone(),
                        end,
                        expected: Box::new(expected),
                        actual: Box::new(actual),
                        span: span_of(form, &Location::root(Origin::Expression)),
                    });
                    continue;
                }
                ends.push(body);
            }
            if let Ok(ends) = <[CheckedBody; 2]>::try_from(ends) {
                slots.related.push(RelatedDraft {
                    node: ProtocolNodeId::new(node),
                    relationship,
                    ends,
                    canonical_index: None,
                });
            }
        }
    }

    for choice in &protocol.choices {
        let node = choice.declaration;
        let readable = flow.input(node);
        let before = checker.refusals.len();
        let visible: Vec<Option<CheckedBody>> = choice
            .visible
            .iter()
            .map(|entry| {
                checker.slot(
                    &Slot {
                        owner: SlotOwner::Node(node),
                        kind: SlotKind::Visible,
                        form: entry,
                        goal: Goal::Infer,
                        readable: &readable,
                        bars_model_state: true,
                    },
                    &mut cx,
                )
            })
            .collect();
        let visible_are_expressions = checker.expression_entries(node, &choice.visible, &visible);
        let cases: Vec<Option<CheckedCase>> = choice
            .cases
            .iter()
            .map(|case| {
                checker
                    .slot(
                        &Slot {
                            owner: SlotOwner::Node(node),
                            kind: SlotKind::Guard,
                            form: &case.guard,
                            goal: Goal::Boolean,
                            readable: &readable,
                            bars_model_state: true,
                        },
                        &mut cx,
                    )
                    .map(|guard| construct::checked_case(case.name.name.clone(), guard))
            })
            .collect();
        if checker.refusals.len() != before || !visible_are_expressions {
            continue;
        }
        let guards: Vec<&ExpressionForm> = choice.cases.iter().map(|case| &case.guard).collect();
        if !checker.facts(
            node,
            &choice.owner.name,
            &choice.visible,
            &guards,
            &readable,
        ) {
            continue;
        }
        match partition(choice, &guards, &mut cx) {
            Ok(None) => {}
            Ok(Some(refused)) => {
                checker.refusals.push((refused.span(), refusal(refused)));
                continue;
            }
            Err(limit) => {
                checker.refusals.push((choice.name.span, limit));
                continue;
            }
        }
        let (Some(owner), Some(visible), Some(cases)) = (
            role_index(protocol, &choice.owner.name),
            visible.into_iter().collect::<Option<Vec<_>>>(),
            cases.into_iter().collect::<Option<Vec<_>>>(),
        ) else {
            // `protocol_clause::content` refuses the owner.
            unresolved = true;
            continue;
        };
        slots.choices.push(construct::checked_choice(
            ProtocolNodeId::new(node),
            owner,
            visible,
            cases,
        ));
    }

    for repeat in &protocol.repeats {
        let node = repeat.declaration;
        let mut readable = flow.input(node);
        // The binders the body declares: those readable after it that were
        // not readable at the repeat's entry.
        let body_binders: BTreeSet<usize> = checked
            .controls
            .control(ProtocolNodeId::new(node))
            .and_then(|control| control.children().first())
            .map_or_else(BTreeSet::new, |body| flow.output(body.index()))
            .difference(&readable)
            .copied()
            .collect();
        readable.extend(body_binders.iter().copied());
        let before = checker.refusals.len();
        let decision = |checker: &mut Checker<'_, '_>,
                        cx: &mut CheckContext<'_, Scope>,
                        form: &ExpressionForm,
                        kind: SlotKind,
                        goal: Goal<'_>,
                        bars_model_state: bool| {
            checker.slot(
                &Slot {
                    owner: SlotOwner::Node(node),
                    kind,
                    form,
                    goal,
                    readable: &readable,
                    bars_model_state,
                },
                cx,
            )
        };
        let visible: Vec<Option<CheckedBody>> = repeat
            .visible
            .iter()
            .map(|entry| {
                decision(
                    &mut checker,
                    &mut cx,
                    entry,
                    SlotKind::Visible,
                    Goal::Infer,
                    true,
                )
            })
            .collect();
        let visible_are_expressions = checker.expression_entries(node, &repeat.visible, &visible);
        let guard = decision(
            &mut checker,
            &mut cx,
            &repeat.guard,
            SlotKind::Guard,
            Goal::Boolean,
            true,
        );
        let reads_body = |body: &CheckedBody| {
            body.root().descendants().into_iter().any(|node| {
                matches!(node.kind(), NodeKind::Local(local) if body_binders.contains(local))
            })
        };
        let post_test = guard.as_ref().is_some_and(reads_body);
        if post_test && repeat.max.as_ref().is_some_and(|max| max.value == 0) {
            checker.refuse(ProtocolAnchorCause::RepeatMaxConflict {
                repeat: repeat.name.name.clone(),
                span: repeat.name.span,
            });
        }
        let loop_proof = repeat.loop_proof.as_ref().map(|proof| {
            let invariant = decision(
                &mut checker,
                &mut cx,
                &proof.invariant,
                SlotKind::Invariant,
                Goal::Boolean,
                false,
            );
            let variant = decision(
                &mut checker,
                &mut cx,
                &proof.variant,
                SlotKind::Variant,
                Goal::Infer,
                false,
            );
            let variant = variant.filter(|body| {
                let actual = body.root().value_type();
                let well_founded =
                    match is_well_founded(checker.declarations.scope, actual, cx.exact()) {
                        Ok(well_founded) => well_founded,
                        Err(stop) => {
                            checker.stopped(&stop);
                            return false;
                        }
                    };
                if !well_founded {
                    let span = decision_span(&proof.variant).unwrap_or(repeat.name.span);
                    let Some(actual) = checker.copy(actual, cx.exact()) else {
                        return false;
                    };
                    checker.refuse(ProtocolAnchorCause::VariantType {
                        repeat: repeat.name.name.clone(),
                        expected: Box::new(ValueType::Integer),
                        actual: Box::new(actual),
                        span,
                    });
                }
                well_founded
            });
            (invariant, variant)
        });
        if checker.refusals.len() != before
            || !visible_are_expressions
            || !checker.facts(
                node,
                &repeat.owner.name,
                &repeat.visible,
                &[&repeat.guard],
                &readable,
            )
        {
            continue;
        }
        let loop_proof = match loop_proof {
            None => Some(None),
            Some((Some(invariant), Some(variant))) => {
                Some(Some(construct::checked_loop_proof(invariant, variant)))
            }
            Some(_) => None,
        };
        let decisions_read_body = visible.iter().flatten().any(reads_body)
            || loop_proof.as_ref().is_some_and(|proof| {
                proof.as_ref().is_some_and(|proof| {
                    reads_body(proof.invariant()) || reads_body(proof.variant())
                })
            });
        let (Some(owner), Some(visible), Some(guard), Some(loop_proof)) = (
            role_index(protocol, &repeat.owner.name),
            visible.into_iter().collect::<Option<Vec<_>>>(),
            guard,
            loop_proof,
        ) else {
            // `protocol_clause::content` refuses the owner.
            unresolved = true;
            continue;
        };
        slots.repeats.push(construct::checked_repeat(
            ProtocolNodeId::new(node),
            owner,
            visible,
            repeat.max.as_ref().map(|max| max.value),
            post_test,
            readable.clone(),
            decisions_read_body,
            loop_proof,
            guard,
        ));
    }

    // FR-218 "Scopes", FSpec FR-465 "Role": each replicated role's
    // authored `max` is at least 1, and its lifetime is recorded: the
    // `scope` region, or the `until` predicate over `C0` and the role's
    // binder.
    let no_reads = BTreeSet::new();
    let mut regions = None;
    for (index, role) in protocol.roles.iter().enumerate() {
        let Some(replicated) = &role.replicated else {
            continue;
        };
        if replicated.max == 0 {
            checker.refuse(ProtocolAnchorCause::RoleMax {
                role: role.name.name.clone(),
                minimum: 1,
                actual: replicated.max,
                span: replicated.max_span,
            });
        }
        let lifetime = match &replicated.lifetime {
            RoleLifetime::Workflow(_) => Some(CheckedLifetime::Workflow),
            RoleLifetime::Scope(_) => Some(CheckedLifetime::Scope(
                regions
                    .get_or_insert_with(|| RoleRegions::new(protocol, &checked.controls))
                    .of(&role.name.name),
            )),
            RoleLifetime::Until(predicate) if checker.role_binders.contains_key(&index) => checker
                .named_slot(
                    &Slot {
                        owner: SlotOwner::Role(index),
                        kind: SlotKind::Lifetime,
                        form: predicate,
                        goal: Goal::Boolean,
                        readable: &no_reads,
                        bars_model_state: false,
                    },
                    &mut cx,
                )
                .map(|(predicate, slot_names)| CheckedLifetime::Until {
                    predicate,
                    slot_names,
                }),
            RoleLifetime::Until(_) => None,
        };
        let population = if declarations
            .scope
            .for_declaration(&protocol.name.name, cx.exact())
            .model_selection(&role.context.name)
            .is_some()
        {
            // A model alias is a whole-model role context, not an object
            // type with a population. `protocol_controls` reports the
            // unsupported replicated form at the alias.
            None
        } else {
            match role_population(protocol, role, replicated, declarations, cx.exact()) {
                Ok(population) => Some(population),
                Err(cause) => {
                    checker.refuse(cause);
                    None
                }
            }
        };
        if let (Some(lifetime), Some(population), true) = (lifetime, population, replicated.max > 0)
        {
            slots.roles.push(construct::checked_replicated_role(
                index,
                population,
                replicated.max,
                lifetime,
            ));
        }
    }

    // FR-211 "The `terminal` member": `terminal when { P }` is a Boolean
    // predicate over the model observation (the `over` input) and, under
    // `on origin`, the protocol captures (FSpec FR-464 stage `terminal`,
    // FR-429). Any other binder, the `on each` binder included, is out of
    // scope. A second member is `protocol_controls`' refusal; the first is
    // the one recorded.
    let origin = matches!(protocol.activation, ActivationForm::Origin);
    let terminal_readable: BTreeSet<usize> = checker
        .binders
        .iter()
        .enumerate()
        .filter(|(_, binder)| match binder.origin {
            BinderOrigin::Input => true,
            BinderOrigin::Capture => origin,
            BinderOrigin::Activation | BinderOrigin::Node(_) => false,
        })
        .map(|(index, _)| index)
        .collect();
    let terminal = protocol.members.iter().find_map(|member| match member {
        ProtocolMemberForm::Terminal(terminal) => Some(terminal),
        ProtocolMemberForm::Scheduling(_) => None,
    });
    slots.scheduling = if protocol
        .members
        .iter()
        .any(|member| matches!(member, ProtocolMemberForm::Scheduling(_)))
    {
        CheckedScheduling::Adversarial
    } else {
        CheckedScheduling::Fair
    };
    slots.terminal = match terminal {
        None => CheckedTerminalMember::None,
        Some(TerminalForm::Any { .. }) => CheckedTerminalMember::Any,
        Some(TerminalForm::When { predicate, .. }) => checker
            .named_slot(
                &Slot {
                    owner: SlotOwner::Clause,
                    kind: SlotKind::Terminal,
                    form: predicate,
                    goal: Goal::Boolean,
                    readable: &terminal_readable,
                    bars_model_state: false,
                },
                &mut cx,
            )
            .map_or(CheckedTerminalMember::None, |(predicate, slot_names)| {
                CheckedTerminalMember::When {
                    predicate,
                    slot_names,
                }
            }),
    };

    if checker.refusals.is_empty() {
        let nested = nested_repeats(protocol, checked);
        let mut false_feasible = BTreeMap::new();
        for repeat in protocol
            .repeats
            .iter()
            .filter(|repeat| nested.contains(&ProtocolNodeId::new(repeat.declaration)))
        {
            let repeat_atoms = atoms(&repeat.visible, &[&repeat.guard]);
            let repeat_atom_indices = atom_indices(&repeat.guard, &repeat_atoms);
            let mut valuation = vec![false; repeat_atoms.expressions.len()];
            let mut scratch = EvaluationScratch::default();
            let mut can_exit = false;
            loop {
                if let Err(stop) = cx.exec.bounds().poll() {
                    checker.refusals.push((
                        repeat.name.span,
                        super::stage_exec::stop_refusal(&Location::root(Origin::Expression), &stop),
                    ));
                    break;
                }
                let Some(guard) = evaluate(
                    &repeat.guard,
                    &repeat_atom_indices,
                    &valuation,
                    &mut scratch,
                ) else {
                    checker.refusals.push((
                        repeat.name.span,
                        SemanticCheckRefusal {
                            location: Location::root(Origin::Expression),
                            cause: Box::new(CheckCause::InternalFault(Box::new(
                                super::refusal::KeyFault::StageFault(
                                    filament_semantic_value::catalog::InternalFault::new(
                                        "check.protocol",
                                        "repeat-guard-atoms",
                                    ),
                                ),
                            ))),
                        },
                    ));
                    break;
                };
                if !guard {
                    can_exit = true;
                    break;
                }
                let mut bit = 0;
                while bit < valuation.len() && valuation[bit] {
                    valuation[bit] = false;
                    bit += 1;
                }
                if bit == valuation.len() {
                    break;
                }
                valuation[bit] = true;
            }
            false_feasible.insert(ProtocolNodeId::new(repeat.declaration), can_exit);
        }
        if checker.refusals.is_empty() {
            checker
                .refusals
                .extend(crate::check::protocol_clause::progress(
                    protocol,
                    checked,
                    profile,
                    &false_feasible,
                ));
        }
    }
    if !checker.refusals.is_empty() {
        checker.refusals.sort_by_key(|(span, _)| span.start);
        return Slots::Refused(
            checker
                .refusals
                .into_iter()
                .map(|(_, refusal)| refusal)
                .collect(),
        );
    }
    if unresolved {
        return Slots::Unresolved;
    }
    slots.readers = checker
        .binders
        .iter()
        .zip(&checker.readers)
        .map(|(binder, readers)| {
            (
                binder.name.clone(),
                readers.iter().copied().map(ProtocolNodeId::new).collect(),
            )
        })
        .collect();
    slots.entries = flow
        .inputs
        .into_iter()
        .map(|(node, entry)| (ProtocolNodeId::new(node), entry))
        .collect();
    slots.root_out = flow.root_out;
    slots.formed_units = std::mem::take(&mut checker.formed_units);
    slots.binders = std::mem::take(&mut checker.binders)
        .into_iter()
        .map(|binder| {
            construct::checked_slot_binder(
                binder.name,
                binder.value_type,
                match binder.origin {
                    BinderOrigin::Node(node) => Some(ProtocolNodeId::new(node)),
                    BinderOrigin::Input | BinderOrigin::Activation | BinderOrigin::Capture => None,
                },
                binder_ranges(protocol, &binder.origin),
            )
        })
        .collect();
    Slots::Checked(Box::new(slots), checker.nodes)
}

/// Whether a binder of `origin` ranges over the records its step enumerates.
fn binder_ranges(protocol: &ProtocolDeclarationForm, origin: &BinderOrigin) -> bool {
    match *origin {
        BinderOrigin::Node(node) => protocol.declarations.get(node).is_some_and(|declaration| {
            matches!(
                declaration.kind,
                ProtocolNodeKind::Event
                    | ProtocolNodeKind::Effect
                    | ProtocolNodeKind::Commit
                    | ProtocolNodeKind::Send
                    | ProtocolNodeKind::Receive
                    | ProtocolNodeKind::Finish
            )
        }),
        // The activation binder ranges over the trigger records an
        // `activate` step enumerates (ADR-027 ST-13, TS-5).
        BinderOrigin::Activation => true,
        BinderOrigin::Input | BinderOrigin::Capture => false,
    }
}

/// The `repeat`s inside the `body` of another `repeat`, at any depth
/// through any control (FSpec FR-464 "Nested `repeat` rule"). A `repeat`
/// reached only through an `exhausted` control is not one.
fn nested_repeats(
    protocol: &ProtocolDeclarationForm,
    checked: &ProtocolDraft,
) -> BTreeSet<ProtocolNodeId> {
    let controls: BTreeMap<ProtocolNodeId, &filament_checked::model::protocol::CheckedControl> =
        checked
            .controls
            .controls()
            .iter()
            .map(|control| (control.node(), control))
            .collect();
    let repeats = FirstBy::new(&protocol.repeats, |repeat| repeat.declaration);
    let mut nested = BTreeSet::new();
    let mut stack = vec![(
        checked
            .controls
            .controls()
            .first()
            .map(|control| control.node()),
        false,
    )];
    while let Some((Some(node), in_body)) = stack.pop() {
        let Some(control) = controls.get(&node) else {
            continue;
        };
        let is_repeat = control.kind() == ProtocolNodeKind::Repeat;
        if is_repeat && in_body {
            nested.insert(node);
        }
        let body = if is_repeat {
            repeats.get(&node.index()).and_then(|form| {
                crate::check::protocol_clause::repeat_body(protocol, control, form)
            })
        } else {
            None
        };
        stack.extend(control.children().iter().map(|&child| {
            // A repeat's body is in a body; its `exhausted` control keeps
            // what holds at the repeat.
            (
                Some(child),
                if is_repeat {
                    body == Some(child) || in_body
                } else {
                    in_body
                },
            )
        }));
    }
    nested
}

/// The `run` tree's parents, and the nodes `by` each role (an `attempt`,
/// `event` or `commit` written `by` it, a `send` or `receive` it owns by its
/// channel, a `choice` or `repeat` it owns), found once for every role.
struct RoleRegions<'a> {
    parents: HashMap<usize, ProtocolNodeId>,
    members: HashMap<&'a str, Vec<ProtocolNodeId>>,
}

impl<'a> RoleRegions<'a> {
    #[implements("NFR-011-AC-1")]
    fn new(protocol: &'a ProtocolDeclarationForm, tree: &CheckedControlTree) -> Self {
        let mut held = HashSet::new();
        let mut parents = HashMap::new();
        for control in tree.controls() {
            step();
            held.insert(control.node().index());
            for child in control.children() {
                step();
                parents.insert(child.index(), control.node());
            }
        }
        let mut members: HashMap<&str, Vec<ProtocolNodeId>> = HashMap::new();
        let mut member = |role: &'a str, node: usize| {
            step();
            if held.contains(&node) {
                members
                    .entry(role)
                    .or_default()
                    .push(ProtocolNodeId::new(node));
            }
        };
        let written = WrittenOwners::new(protocol);
        for (index, declaration) in protocol.declarations.iter().enumerate() {
            if let Some(role) = written.of(index) {
                member(role, index);
            }
            if let Some(role) = &declaration.role {
                member(&role.name, index);
            }
        }
        for choice in &protocol.choices {
            member(&choice.owner.name, choice.declaration);
        }
        for repeat in &protocol.repeats {
            member(&repeat.owner.name, repeat.declaration);
        }
        Self { parents, members }
    }

    /// FR-218 "Scopes": the smallest control of the `run` tree that strictly
    /// holds every node `by` the role `role`: the lowest common ancestor of
    /// those nodes' parents, the root standing for itself.
    #[implements("NFR-011-AC-1")]
    fn of(&self, role: &str) -> Option<ProtocolNodeId> {
        let mut containers = self.members.get(role)?.iter().map(|member| {
            self.parents
                .get(&member.index())
                .copied()
                .unwrap_or(*member)
        });
        // The first container's chain of ancestors, root first.
        let mut path = vec![containers.next()?];
        while let Some(parent) = path.last().and_then(|at| self.parents.get(&at.index())) {
            step();
            path.push(*parent);
        }
        path.reverse();
        // The depth on `path` where each node walked so far joins it, so no
        // node is walked twice.
        let mut joins: HashMap<usize, usize> = path
            .iter()
            .enumerate()
            .map(|(depth, node)| (node.index(), depth))
            .collect();
        let mut shared = path.len().checked_sub(1)?;
        for container in containers {
            let mut walked = Vec::new();
            let mut at = container;
            let join = loop {
                step();
                if let Some(&join) = joins.get(&at.index()) {
                    break join;
                }
                walked.push(at.index());
                at = *self.parents.get(&at.index())?;
            };
            joins.extend(walked.into_iter().map(|node| (node, join)));
            shared = shared.min(join);
        }
        path.get(shared).copied()
    }
}

/// ADR-027 RR-1: the population `role r each T from pop` is drawn from, the
/// one the domain package that declares `T` declares under the name `pop`.
fn role_population(
    protocol: &ProtocolDeclarationForm,
    role: &RoleForm,
    replicated: &ReplicatedRoleForm,
    declarations: &ClauseDeclarations<'_>,
    exact: Exact<'_>,
) -> Result<DeclarationKey, ProtocolAnchorCause> {
    let name = &replicated.population;
    let missing = || ProtocolAnchorCause::MissingRolePopulation {
        role: role.name.name.clone(),
        population: PopulationName::decode(name.name.clone()),
        span: name.span,
    };
    // The package that declares `T` is the one its resolved type belongs to.
    let element = declarations
        .scope
        .for_declaration(&protocol.name.name, exact)
        .object_type_named(&role.context.name)
        .ok_or_else(missing)?;
    let model = declarations
        .models
        .iter()
        .find(|model| model.type_key(element.clone()).is_some())
        .ok_or_else(missing)?;
    let found = model
        .named_populations()
        .find(|record| record.name == name.name)
        .ok_or_else(missing)?;
    if found.members.contains(&element) {
        Ok(found.key.clone())
    } else {
        Err(ProtocolAnchorCause::RolePopulationType {
            role: role.name.name.clone(),
            population: PopulationName::decode(name.name.clone()),
            span: name.span,
        })
    }
}

/// The index of the role `name` among `protocol`'s roles.
fn role_index(protocol: &ProtocolDeclarationForm, name: &str) -> Option<usize> {
    protocol
        .roles
        .iter()
        .position(|role| role.name.name == name)
}

/// FR-218 "Choice and repeat decisions": the `choice`'s guards are proved
/// exhaustive and exclusive over its atoms as independent Booleans. Returns
/// the refusal a gap or an overlap gives, or the refusal of a proof whose
/// enumeration (every guard under every valuation) exceeds the checking
/// stage's work budget.
fn partition(
    choice: &fsl_forms::ChoiceForm,
    guards: &[&ExpressionForm],
    cx: &mut CheckContext<'_, Scope>,
) -> Result<Option<ProtocolAnchorCause>, SemanticCheckRefusal> {
    let atoms = atoms(&choice.visible, guards);
    let guard_atom_indices = guards
        .iter()
        .map(|guard| atom_indices(guard, &atoms))
        .collect::<Vec<_>>();
    let mut missing = false;
    let mut duplicate = false;
    let mut involved: BTreeSet<usize> = BTreeSet::new();
    let mut valuation = vec![false; atoms.expressions.len()];
    let mut scratch = EvaluationScratch::default();
    loop {
        if let Err(stop) = cx.exec.bounds().poll() {
            return Err(super::stage_exec::stop_refusal(
                &Location::root(Origin::Expression),
                &stop,
            ));
        }
        let mut covering = Vec::new();
        for (index, guard) in guards.iter().enumerate() {
            // Every subterm of a guard is an atom, a Boolean literal or a
            // connective (`atoms`), so each guard has a value.
            let Some(value) = evaluate(guard, &guard_atom_indices[index], &valuation, &mut scratch)
            else {
                return Err(SemanticCheckRefusal {
                    location: Location::root(Origin::Expression),
                    cause: Box::new(CheckCause::InternalFault(Box::new(
                        super::refusal::KeyFault::StageFault(
                            filament_semantic_value::catalog::InternalFault::new(
                                "check.protocol",
                                "choice-guard-atoms",
                            ),
                        ),
                    ))),
                });
            };
            if value {
                covering.push(index);
            }
        }
        match covering.len() {
            0 => {
                missing = true;
                involved.extend(0..guards.len());
            }
            1 => {}
            _ => {
                duplicate = true;
                involved.extend(covering);
            }
        }
        let mut bit = 0;
        while bit < valuation.len() && valuation[bit] {
            valuation[bit] = false;
            bit += 1;
        }
        if bit == valuation.len() {
            break;
        }
        valuation[bit] = true;
    }
    let failed: Vec<ArmFault> = [
        (missing, ArmFault::MissingArm),
        (duplicate, ArmFault::DuplicateArm),
    ]
    .into_iter()
    .filter_map(|(found, fault)| found.then_some(fault))
    .collect();
    if failed.is_empty() {
        return Ok(None);
    }
    Ok(Some(ProtocolAnchorCause::Exhaustiveness {
        choice: choice.name.name.clone(),
        cases: involved
            .into_iter()
            .filter_map(|index| choice.cases.get(index))
            .map(|case| case.name.name.clone())
            .collect(),
        failed: fsl_foundation::NonEmptyVec::try_from_vec(failed)
            .expect("failed contains a missing or duplicate arm"),
        span: Span {
            start: choice.span.start,
            end: choice.owner.span.end,
        },
    }))
}

/// The span of a decision slot's whole expression: the site its tree is
/// rooted at (FR-096).
/// FR-218-AC-43: whether a loop variant of `value_type` has a well-founded
/// order: an integer, or a tuple of integers compared lexicographically.
fn is_well_founded(
    scope: &Scope,
    value_type: &ValueType,
    exact: Exact<'_>,
) -> Result<bool, filament_exact::Stop> {
    Ok(match value_type {
        ValueType::Integer | ValueType::Int(_) => true,
        ValueType::Composite(key) => scope
            .types()
            .composite(key, exact.bounds(), exact.storage())?
            .is_some_and(|declaration| match declaration.shape() {
                CompositeShape::Tuple(types) => types
                    .iter()
                    .all(|member| matches!(member, ValueType::Integer | ValueType::Int(_))),
                CompositeShape::Record(_) | CompositeShape::Union(_) => false,
            }),
        _ => false,
    })
}

pub(crate) fn decision_span(form: &ExpressionForm) -> Option<Span> {
    form.spans.span(form.spans.root())
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod tests;

/// The binders readable at each control's entry, and after the root.
struct Flow {
    inputs: BTreeMap<usize, BTreeSet<usize>>,
    outputs: BTreeMap<usize, BTreeSet<usize>>,
    root_out: BTreeSet<usize>,
}

impl Flow {
    fn input(&self, node: usize) -> BTreeSet<usize> {
        self.inputs.get(&node).cloned().unwrap_or_default()
    }

    fn output(&self, node: usize) -> BTreeSet<usize> {
        self.outputs.get(&node).cloned().unwrap_or_default()
    }

    /// FSpec FR-466 "Binder scope" over `checked`'s control tree, from the
    /// root's `C0` (`roots`), on an explicit stack.
    fn of(
        protocol: &ProtocolDeclarationForm,
        checked: &ProtocolDraft,
        node_binder: &BTreeMap<usize, usize>,
        roots: BTreeSet<usize>,
    ) -> Self {
        let tree = &checked.controls;
        let mut inputs: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
        let mut outs: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
        let Some(root) = tree.root() else {
            return Self {
                inputs,
                outputs: outs,
                root_out: roots,
            };
        };
        let parallels = FirstBy::new(&protocol.parallels, |form| form.declaration);
        let awaits = FirstBy::new(&protocol.awaits, |form| form.declaration);
        let kind_of = |node: usize| {
            protocol
                .declarations
                .get(node)
                .map(|declaration| declaration.kind)
        };
        // (node, its input, the index of the next child to enter)
        let mut stack: Vec<(usize, BTreeSet<usize>, usize)> = vec![(root.node().index(), roots, 0)];
        while let Some(top) = stack.last_mut() {
            let (node, next) = (top.0, top.2);
            if next == 0 {
                inputs.insert(node, top.1.clone());
            }
            step();
            let children = children_of(tree, node);
            if let Some(child) = children.get(next).map(|child| child.index()) {
                top.2 += 1;
                let child_input = match kind_of(node) {
                    Some(ProtocolNodeKind::Sequence) if next > 0 => children
                        .get(next - 1)
                        .and_then(|previous| outs.get(&previous.index()))
                        .cloned()
                        .unwrap_or_default(),
                    Some(ProtocolNodeKind::Await) => {
                        match await_part(&awaits, protocol, node, child) {
                            AwaitPart::Then => children
                                .iter()
                                .map(|sibling| sibling.index())
                                .find(|&sibling| {
                                    matches!(
                                        await_part(&awaits, protocol, node, sibling),
                                        AwaitPart::Event
                                    )
                                })
                                .and_then(|event| outs.get(&event))
                                .cloned()
                                .unwrap_or_default(),
                            AwaitPart::Event | AwaitPart::Timeout => top.1.clone(),
                        }
                    }
                    _ => top.1.clone(),
                };
                stack.push((child, child_input, 0));
                continue;
            }
            let Some((node, input, _)) = stack.pop() else {
                break;
            };
            let out_of =
                |child: &ProtocolNodeId| outs.get(&child.index()).cloned().unwrap_or_default();
            let out = match kind_of(node) {
                Some(
                    ProtocolNodeKind::Send
                    | ProtocolNodeKind::Receive
                    | ProtocolNodeKind::Attempt
                    | ProtocolNodeKind::Effect
                    | ProtocolNodeKind::Event
                    | ProtocolNodeKind::Commit,
                ) => {
                    let mut out = input;
                    out.extend(node_binder.get(&node));
                    out
                }
                Some(ProtocolNodeKind::Sequence) => children.last().map(out_of).unwrap_or(input),
                Some(ProtocolNodeKind::Branch | ProtocolNodeKind::Case) => {
                    children.first().map(out_of).unwrap_or(input)
                }
                Some(ProtocolNodeKind::Parallel) => {
                    let all = parallels.get(&node).is_some_and(|parallel| {
                        matches!(parallel.join.value, fsl_forms::JoinPolicy::All)
                    });
                    let mut out = input;
                    if all {
                        for branch in children {
                            out.extend(out_of(branch));
                        }
                    }
                    out
                }
                Some(
                    ProtocolNodeKind::Choice
                    | ProtocolNodeKind::Repeat
                    | ProtocolNodeKind::Await
                    | ProtocolNodeKind::Check
                    | ProtocolNodeKind::Fence
                    | ProtocolNodeKind::Finish
                    | ProtocolNodeKind::CompensateTemplate,
                )
                | None => input,
            };
            outs.insert(node, out);
        }
        let root_out = outs.get(&root.node().index()).cloned().unwrap_or_default();
        Self {
            inputs,
            outputs: outs,
            root_out,
        }
    }
}

/// Which part of an `await` a child of it is.
enum AwaitPart {
    Event,
    Then,
    Timeout,
}

/// The controls `node` holds, borrowed from the tree.
fn children_of(tree: &CheckedControlTree, node: usize) -> &[ProtocolNodeId] {
    tree.control(ProtocolNodeId::new(node))
        .map_or(&[][..], |control| control.children())
}

fn await_part(
    awaits: &FirstBy<usize, &fsl_forms::AwaitForm>,
    protocol: &ProtocolDeclarationForm,
    node: usize,
    child: usize,
) -> AwaitPart {
    let span = protocol
        .declarations
        .get(child)
        .map(|declaration| declaration.name.span);
    let form = awaits.get(&node);
    match (form, span) {
        (Some(form), Some(span)) if span == form.matched.span => AwaitPart::Event,
        (Some(form), Some(span)) if form.then.start <= span.start && span.end <= form.then.end => {
            AwaitPart::Then
        }
        _ => AwaitPart::Timeout,
    }
}
