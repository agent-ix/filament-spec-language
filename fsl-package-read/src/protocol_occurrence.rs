// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-384: the protocol occurrence schema and the runtime binding requirements,
//! derived from the protocol nodes of a checked package.
//!
//! The derivation reads protocol nodes only. It runs over the in-process
//! checked package ([`CheckedPackage::protocol_occurrence_schemas`]) and over
//! the package IR's reader admits ([`protocol_occurrence_schemas_from_read`]);
//! both adapt their node bodies into one neutral term tree and share one
//! derivation, so the two results are equal by construction and by test.
//! Nothing here fabricates a workflow instance, role instance, repeat
//! ordinal, delivery or clock observation: those are the consumer's.

use std::collections::{BTreeMap, BTreeSet};
use std::marker::PhantomData;

use crate::wire_id::WireIdError;
use filament_contract_model::{
    CheckedNodeKind, CheckedNodeTag, CheckedPackageV2, CheckedTerm, LiteralKind, ProtocolForm,
};
use filament_exact::{Bounds, Integer, NodeKey, Stop, StorageBudget};
use fsl_foundation::ident::PopulationName;
use fsl_foundation::walk::{fold, Entered, Fold, Kids};
use fsl_semantics::check::{
    BindingValue, BodyTerm, GroupMember, GroupTerm, LeafTerm, LiteralValue, MemberTerm, NodeTag,
    TupleMember,
};
use fsl_semantics::value::Member;
use ix_trace_rs::string_edge;

use crate::checked::CheckedPackage;
use crate::read::wire_graph;

/// Why a protocol node could not be read into the occurrence schema.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
#[non_exhaustive]
pub enum OccurrenceRefusal {
    /// A protocol node does not have the body layout FSpec FR-464 to FR-466
    /// define, so a member FR-384 reads is missing or has the wrong shape.
    #[error("protocol node has no well-formed `{member}` member")]
    Malformed {
        /// The protocol node.
        node: NodeKey,
        /// The member that is missing or misshapen.
        member: &'static str,
    },
    /// A node a protocol names is not a node of the package.
    #[error("protocol node names a node the package does not hold")]
    UnknownNode {
        /// The protocol node holding the reference.
        node: NodeKey,
    },
    /// A protocol node's `semantic_form` is not a closed `protocol` form, or
    /// a control node's operator is not one of the thirteen control forms.
    #[error("protocol node has an unrecognised `{member}`")]
    Unrecognised {
        /// The protocol node.
        node: NodeKey,
        /// The member that names no closed form.
        member: &'static str,
    },
    /// The wire identities of the package do not decode to structural keys.
    #[error("package node identities do not decode to structural keys: {0}")]
    Identity(#[source] WireIdError),
    /// The caller's bounds stopped the derivation.
    #[error("the protocol occurrence derivation stopped: {0:?}")]
    Stopped(Stop),
}

impl From<Stop> for OccurrenceRefusal {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

impl From<WireIdError> for OccurrenceRefusal {
    fn from(error: WireIdError) -> Self {
        match error {
            WireIdError::Stopped(stop) => Self::Stopped(stop),
            error => Self::Identity(error),
        }
    }
}

/// The caller's bounds and storage owner for one derivation; every integer
/// the derivation retains is copied under them.
#[derive(Clone, Copy)]
struct Limits<'b> {
    bounds: &'b Bounds,
    storage: &'b StorageBudget,
}

impl Limits<'_> {
    fn copy(self, value: &Integer) -> Result<Integer, Stop> {
        value.checked_copy(self.bounds, self.storage)
    }
}

/// The thirteen protocol control forms (FSpec FR-465 "Controls"), closed at
/// the intake edge so no later code compares an operator string.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum ControlOperator {
    /// `sequence`.
    Sequence,
    /// `choice`.
    Choice,
    /// `parallel`.
    Parallel,
    /// `repeat`.
    Repeat,
    /// `await`.
    Await,
    /// `check`.
    Check,
    /// `send`.
    Send,
    /// `receive`.
    Receive,
    /// `attempt`.
    Attempt,
    /// `effect`.
    Effect,
    /// `event`.
    Event,
    /// `commit`.
    Commit,
    /// `fence`.
    Fence,
}

impl ControlOperator {
    /// The control form a wire operator word names, `None` for any other word.
    // Intake edge: the one total conversion of an operator word.
    #[string_edge]
    fn from_wire(word: &str) -> Option<Self> {
        Some(match word {
            "sequence" => Self::Sequence,
            "choice" => Self::Choice,
            "parallel" => Self::Parallel,
            "repeat" => Self::Repeat,
            "await" => Self::Await,
            "check" => Self::Check,
            "send" => Self::Send,
            "receive" => Self::Receive,
            "attempt" => Self::Attempt,
            "effect" => Self::Effect,
            "event" => Self::Event,
            "commit" => Self::Commit,
            "fence" => Self::Fence,
            _ => return None,
        })
    }
}

/// How long a replicated role's spawned object lives (FSpec FR-428).
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum RoleLifetime {
    /// `workflow`.
    Workflow,
    /// `scope`.
    Scope,
    /// `until`.
    Until,
}

impl RoleLifetime {
    /// The lifetime a wire word names, `None` for any other word.
    // Intake edge: the one total conversion of a lifetime word.
    #[string_edge]
    fn from_wire(word: &str) -> Option<Self> {
        Some(match word {
            "workflow" => Self::Workflow,
            "scope" => Self::Scope,
            "until" => Self::Until,
            _ => return None,
        })
    }
}

/// The repeat dimension a control holds in a runtime key (FR-384 Behavior).
#[derive(Debug, Eq, PartialEq)]
pub enum RepeatDimension {
    /// A control held in a `repeat` body: ordinals in `[0, upper_exclusive)`.
    Iteration {
        /// The `repeat` control that introduces the dimension.
        repeat: NodeKey,
        /// The authored maximum, or `None` for a `repeat` that writes none
        /// (an unbounded domain). Zero is an empty domain.
        upper_exclusive: Option<Integer>,
    },
    /// A control held in the `exhausted` control: the single value is the
    /// authored maximum.
    Exhaustion {
        /// The `repeat` control that introduces the dimension.
        repeat: NodeKey,
        /// The authored maximum.
        value: Integer,
    },
}

/// The participant that owns a control, from the nodes alone.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ControlOwner {
    /// A role node.
    Role(NodeKey),
    /// A `sequence`, `parallel`, `await`, `check` or `fence`: S4 derives no
    /// participant owner for it.
    Structural,
}

/// How many objects a role slot holds.
#[derive(Debug, Eq, PartialEq)]
pub enum RoleReplication {
    /// One role instance for each assessed workflow.
    Static,
    /// A role spawned for each object of a population.
    Replicated {
        /// The authored population.
        population: PopulationName,
        /// The authored spawn maximum.
        max: Integer,
        /// How long a spawned object lives.
        lifetime: RoleLifetime,
    },
}

/// The package and declaration identity of the Port a role is bound to.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RoleModelMember {
    /// The identity of the package that declares the Port.
    pub package: String,
    /// The Port's declaration identity.
    pub node: String,
}

/// One role slot of a protocol.
#[derive(Debug, Eq, PartialEq)]
pub struct RoleSlot {
    /// The role node's key.
    pub key: NodeKey,
    /// The role node's declaration path, one entry for each segment.
    pub path: Vec<String>,
    /// The selected model type node the role is `on` or `each` (FSpec
    /// FR-465 "Role" `model`). A role on a systems Port refers to the Port's
    /// owning object type here; the Port itself is `model_member`.
    pub model: NodeKey,
    /// The selected Port of a role on a Port (FSpec FR-465 "Role"
    /// `model_member`), `None` for every other role.
    pub model_member: Option<RoleModelMember>,
    /// Static, or replicated with population, maximum and lifetime.
    pub replication: RoleReplication,
}

/// One authored control occurrence of a protocol.
#[derive(Debug, Eq, PartialEq)]
pub struct ControlEntry {
    /// The control node's key.
    pub key: NodeKey,
    /// The control node's declaration path, one entry for each segment.
    pub path: Vec<String>,
    /// The control's operator.
    pub operator: ControlOperator,
    /// A role node, or structural.
    pub owner: ControlOwner,
    /// Enclosing repeat dimensions, outermost first.
    pub dimensions: Vec<RepeatDimension>,
}

/// One compensation template of a protocol.
#[derive(Debug, Eq, PartialEq)]
pub struct CompensationEntry {
    /// The template node's key.
    pub key: NodeKey,
    /// The template node's declaration path, one entry for each segment.
    pub path: Vec<String>,
    /// The role that runs the template.
    pub role: NodeKey,
    /// The forward `effect` control the template compensates.
    pub effect: NodeKey,
    /// The template's maximum attempts.
    pub maximum_attempts: Integer,
}

/// The static occurrence schema of one `protocol_clause` node.
#[derive(Debug, Eq, PartialEq)]
pub struct ProtocolOccurrenceSchema {
    /// The `protocol_clause` node's key; the one `workflow-instance` slot.
    pub workflow: NodeKey,
    /// The role slots, ordered by declaration path as UTF-8 bytes.
    pub roles: Vec<RoleSlot>,
    /// The control entries, ordered the same way.
    pub controls: Vec<ControlEntry>,
    /// The compensation entries, ordered the same way.
    pub compensations: Vec<CompensationEntry>,
}

/// The kind of runtime subject a protocol node implies (FSpec FR-210).
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum SubjectKind {
    /// One for the protocol clause.
    WorkflowInstance,
    /// One for each assessed workflow, and for a replicated role one for each
    /// spawned object.
    RoleInstance {
        /// Whether the role is replicated.
        per_spawned_object: bool,
    },
    /// A `send`'s message.
    Message,
    /// A `send`.
    Send,
    /// A `receive`.
    Receive,
    /// A `receive`'s delivery.
    Delivery,
    /// An `attempt`.
    OperationAttempt,
    /// An `effect`.
    BusinessEffect,
    /// A `commit`.
    Commit,
    /// A compensation template.
    Compensation,
    /// A compensation template's attempt.
    CompensationAttempt,
    /// A compensation template's effect.
    CompensationEffect,
    /// The `finish` obligation's workflow-closure observation.
    WorkflowClosure,
}

/// One runtime binding a later runtime satisfies. It carries no authority and
/// no contract: the package lock's `binding_contract` selection supplies them
/// (FSpec FR-465 "Runtime subjects").
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RuntimeBindingRequirement {
    /// The subject kind.
    pub kind: SubjectKind,
    /// The subject node's key.
    pub subject: NodeKey,
    /// The `protocol_clause` node's key.
    pub scope: NodeKey,
}

/// The schema and the binding requirements of one protocol.
#[derive(Debug, Eq, PartialEq)]
pub struct ProtocolOccurrence {
    /// The occurrence schema.
    pub schema: ProtocolOccurrenceSchema,
    /// The runtime binding requirements, ordered by subject declaration path
    /// and then subject kind.
    pub requirements: Vec<RuntimeBindingRequirement>,
}

// ---------------------------------------------------------------------------
// The neutral term tree both node representations adapt into.
// ---------------------------------------------------------------------------

enum Term {
    Ref(NodeKey),
    Integer(Integer),
    Text(String),
    List(Vec<Term>),
    Group(Vec<(String, Term)>),
    Other,
}

impl Drop for Term {
    /// Moves every nested term onto one heap stack and drops each with its
    /// children already taken, so dropping a deep term never recurses.
    fn drop(&mut self) {
        filament_walk::drop_children(self, |term, out| match term {
            Term::List(items) => out.append(items),
            Term::Group(fields) => out.extend(fields.drain(..).map(|(_, term)| term)),
            Term::Ref(_) | Term::Integer(_) | Term::Text(_) | Term::Other => {}
        });
    }
}

struct Raw {
    key: NodeKey,
    form: ProtocolForm,
    /// Set exactly for a `control` node.
    operator: Option<ControlOperator>,
    path: Vec<String>,
    args: Vec<(String, Term)>,
}

impl Raw {
    fn arg(&self, name: &'static str) -> Result<&Term, OccurrenceRefusal> {
        self.args
            .iter()
            .find_map(|(candidate, term)| (candidate == name).then_some(term))
            .ok_or_else(|| self.malformed(name))
    }

    /// The control operator of a control node.
    fn control_operator(&self) -> Result<ControlOperator, OccurrenceRefusal> {
        self.operator.ok_or_else(|| self.malformed("operation"))
    }

    fn malformed(&self, member: &'static str) -> OccurrenceRefusal {
        OccurrenceRefusal::Malformed {
            node: self.key.clone(),
            member,
        }
    }

    fn reference(&self, name: &'static str) -> Result<&NodeKey, OccurrenceRefusal> {
        match self.arg(name)? {
            Term::Ref(key) => Ok(key),
            _ => Err(self.malformed(name)),
        }
    }

    fn references(&self, name: &'static str) -> Result<Vec<&NodeKey>, OccurrenceRefusal> {
        match self.arg(name)? {
            Term::List(items) => items
                .iter()
                .map(|item| match item {
                    Term::Ref(key) => Ok(key),
                    _ => Err(self.malformed(name)),
                })
                .collect(),
            _ => Err(self.malformed(name)),
        }
    }

    /// An optional member: an aggregate of none or one entry.
    fn optional(&self, name: &'static str) -> Result<Option<&Term>, OccurrenceRefusal> {
        match self.arg(name)? {
            Term::List(items) => match items.as_slice() {
                [] => Ok(None),
                [one] => Ok(Some(one)),
                _ => Err(self.malformed(name)),
            },
            _ => Err(self.malformed(name)),
        }
    }

    fn group(&self, name: &'static str) -> Result<&[(String, Term)], OccurrenceRefusal> {
        match self.arg(name)? {
            Term::Group(fields) => Ok(fields),
            Term::List(items) if items.is_empty() => Ok(&[]),
            _ => Err(self.malformed(name)),
        }
    }

    /// The `body` references of a `cases`/`branches` record list.
    fn record_bodies(&self, name: &'static str) -> Result<Vec<&NodeKey>, OccurrenceRefusal> {
        let Term::List(records) = self.arg(name)? else {
            return Err(self.malformed(name));
        };
        records
            .iter()
            .map(|record| match record {
                Term::Group(fields) => field(fields, "body")
                    .and_then(as_ref)
                    .ok_or_else(|| self.malformed(name)),
                _ => Err(self.malformed(name)),
            })
            .collect()
    }
}

fn field<'a>(fields: &'a [(String, Term)], name: &str) -> Option<&'a Term> {
    fields
        .iter()
        .find_map(|(candidate, term)| (candidate == name).then_some(term))
}

fn as_ref(term: &Term) -> Option<&NodeKey> {
    match term {
        Term::Ref(key) => Some(key),
        _ => None,
    }
}

fn as_integer(term: &Term, limits: Limits<'_>) -> Result<Option<Integer>, Stop> {
    match term {
        Term::Integer(integer) => limits.copy(integer).map(Some),
        _ => Ok(None),
    }
}

/// The integer of an optional field, copied under the caller's bounds.
fn field_integer(term: Option<&Term>, limits: Limits<'_>) -> Result<Option<Integer>, Stop> {
    term.map_or(Ok(None), |term| as_integer(term, limits))
}

/// A repeat dimension copied under the caller's bounds.
fn copy_dimension(
    dimension: &RepeatDimension,
    limits: Limits<'_>,
) -> Result<RepeatDimension, Stop> {
    Ok(match dimension {
        RepeatDimension::Iteration {
            repeat,
            upper_exclusive,
        } => RepeatDimension::Iteration {
            repeat: repeat.clone(),
            upper_exclusive: upper_exclusive
                .as_ref()
                .map(|upper| limits.copy(upper))
                .transpose()?,
        },
        RepeatDimension::Exhaustion { repeat, value } => RepeatDimension::Exhaustion {
            repeat: repeat.clone(),
            value: limits.copy(value)?,
        },
    })
}

/// A group is a non-empty run of named members; every other aggregate, the
/// empty one included, is a list.
fn aggregate(members: Vec<(Option<String>, Term)>) -> Term {
    if !members.is_empty() && members.iter().all(|(name, _)| name.is_some()) {
        Term::Group(
            members
                .into_iter()
                .filter_map(|(name, term)| name.map(|name| (name, term)))
                .collect(),
        )
    } else {
        Term::List(
            members
                .into_iter()
                .map(|(name, term)| match name {
                    Some(name) => Term::Group(vec![(name, term)]),
                    None => term,
                })
                .collect(),
        )
    }
}

// --- the in-process adapter ------------------------------------------------

fn leaf(leaf: &LeafTerm, limits: Limits<'_>) -> Result<Term, Stop> {
    Ok(match leaf {
        LeafTerm::Reference { target } => target.admitted().cloned().map_or(Term::Other, Term::Ref),
        LeafTerm::Literal { value, .. } => match value {
            LiteralValue::Text(text) | LiteralValue::String(text) | LiteralValue::Enum(text) => {
                Term::Text(text.clone())
            }
            LiteralValue::Integer(integer) => Term::Integer(limits.copy(integer)?),
            LiteralValue::Count(count) => Term::Integer(Integer::from(*count)),
            _ => Term::Other,
        },
        LeafTerm::DependencyReference { .. } => Term::Other,
    })
}

fn group(group: &GroupTerm, limits: Limits<'_>) -> Result<Term, Stop> {
    let members = group
        .members
        .iter()
        .map(|member| {
            Ok(match member {
                GroupMember::Leaf(value) => (None, leaf(value, limits)?),
                GroupMember::Binding(binding) => {
                    (Some(binding.name.clone()), leaf(&binding.value, limits)?)
                }
            })
        })
        .collect::<Result<_, Stop>>()?;
    Ok(aggregate(members))
}

/// The term of a binding's value when it has no nested members.
fn flat_binding_value(value: &BindingValue, limits: Limits<'_>) -> Result<Term, Stop> {
    Ok(match value {
        BindingValue::Leaf(value) => leaf(value, limits)?,
        BindingValue::Group(value) => group(value, limits)?,
        BindingValue::Tuple(tuple) => Term::List(
            tuple
                .members
                .iter()
                .map(|member| match member {
                    TupleMember::Leaf(value) => leaf(value, limits),
                    TupleMember::Group(value) => group(value, limits),
                })
                .collect::<Result<_, Stop>>()?,
        ),
        BindingValue::Aggregate(_) | BindingValue::ExecutionPoint(_) => Term::Other,
    })
}

/// Adapts a [`MemberTerm`] bottom-up. Only a binding whose value is an
/// aggregate has nested members.
struct AdaptMembers<'t, 'b> {
    limits: Limits<'b>,
    members: PhantomData<&'t MemberTerm>,
}

impl<'t> Fold for AdaptMembers<'t, '_> {
    type Node = &'t MemberTerm;
    /// The name of the binding whose aggregate value is being adapted.
    type Frame = &'t str;
    type Out = (Option<String>, Term);
    type Err = Stop;

    fn enter(
        &mut self,
        member: &'t MemberTerm,
        kids: &mut Kids<'_, '_, &'t MemberTerm>,
    ) -> Result<Entered<&'t str, (Option<String>, Term)>, Stop> {
        Ok(match member {
            MemberTerm::Leaf(value) => Entered::Done((None, leaf(value, self.limits)?)),
            MemberTerm::Group(value) => Entered::Done((None, group(value, self.limits)?)),
            MemberTerm::Binding(binding) => match &binding.value {
                BindingValue::Aggregate(value) => {
                    kids.extend(value.members.iter());
                    Entered::Open(binding.name.as_str())
                }
                other => Entered::Done((
                    Some(binding.name.clone()),
                    flat_binding_value(other, self.limits)?,
                )),
            },
        })
    }

    fn exit(
        &mut self,
        name: &'t str,
        members: &mut [(Option<String>, Term)],
    ) -> Result<(Option<String>, Term), Stop> {
        let members = members
            .iter_mut()
            .map(|member| core::mem::replace(member, (None, Term::Other)))
            .collect();
        Ok((Some(name.to_owned()), aggregate(members)))
    }
}

fn member_term(member: &MemberTerm, limits: Limits<'_>) -> Result<(Option<String>, Term), Stop> {
    fold(
        &mut AdaptMembers {
            limits,
            members: PhantomData,
        },
        member,
    )
}

/// The control operator of a `control` node; every other form has none.
fn control_operator(
    node: &NodeKey,
    form: ProtocolForm,
    word: &str,
) -> Result<Option<ControlOperator>, OccurrenceRefusal> {
    if form != ProtocolForm::Control {
        return Ok(None);
    }
    ControlOperator::from_wire(word)
        .map(Some)
        .ok_or_else(|| OccurrenceRefusal::Unrecognised {
            node: node.clone(),
            member: "operation",
        })
}

fn in_process_nodes(
    package: &CheckedPackage,
    limits: Limits<'_>,
) -> Result<Vec<Raw>, OccurrenceRefusal> {
    let mut nodes = Vec::new();
    for node in package.checker_record().semantic_graph().nodes() {
        if node.node_tag() != NodeTag::Protocol {
            continue;
        }
        let key = node.key();
        let BodyTerm::Application(application) = node.body() else {
            return Err(OccurrenceRefusal::Malformed {
                node: key,
                member: "body",
            });
        };
        let Some(Member::ProfileOperator { operator }) = application.operation.member() else {
            return Err(OccurrenceRefusal::Malformed {
                node: key,
                member: "operation",
            });
        };
        let Some(form) = ProtocolForm::from_wire(node.semantic_form()) else {
            return Err(OccurrenceRefusal::Unrecognised {
                node: key,
                member: "semantic_form",
            });
        };
        let operator = control_operator(&key, form, operator.as_str())?;
        let mut args = Vec::new();
        for argument in &application.arguments {
            if let (Some(name), term) = member_term(argument, limits)? {
                args.push((name, term));
            }
        }
        nodes.push(Raw {
            form,
            operator,
            path: node
                .declaration()
                .map(|path| path.iter().map(|part| part.as_str().to_owned()).collect())
                .unwrap_or_default(),
            key,
            args,
        });
    }
    Ok(nodes)
}

// --- the read-back adapter -------------------------------------------------

/// A wire literal by its declared kind: an `integer` literal is a number or
/// its canonical decimal string, a `string`, `text` or `enum` literal is text.
/// A literal of one kind is never read as the other.
fn read_literal(
    kind: LiteralKind,
    value: &filament_contract_model::CheckedJson,
    limits: Limits<'_>,
) -> Result<Term, Stop> {
    Ok(match kind {
        LiteralKind::Integer => match value.number_text().or_else(|| value.as_str()) {
            Some(text) => crate::exact::integer(text, limits.bounds, limits.storage)?
                .map_or(Term::Other, Term::Integer),
            None => Term::Other,
        },
        LiteralKind::String | LiteralKind::Text | LiteralKind::Enum => value
            .as_str()
            .map_or(Term::Other, |text| Term::Text(text.to_owned())),
        _ => Term::Other,
    })
}

/// The structural key of a wire identity, `None` when it decodes to none.
type ReadKeys<'k> =
    dyn FnMut(&filament_contract_model::CheckedNodeId) -> Result<Option<NodeKey>, Stop> + 'k;

/// Reads a checked term into a [`Term`] bottom-up. A binding yields its name
/// and its value's term; an aggregate and every other shape yield no name.
struct ReadTerms<'k, 't, 'b> {
    keys: &'k mut ReadKeys<'k>,
    limits: Limits<'b>,
    terms: PhantomData<&'t CheckedTerm>,
}

/// What an open node of [`ReadTerms`] is.
enum OpenTerm<'t> {
    Aggregate,
    Binding(&'t str),
}

impl<'t> Fold for ReadTerms<'_, 't, '_> {
    type Node = &'t CheckedTerm;
    type Frame = OpenTerm<'t>;
    type Out = (Option<String>, Term);
    type Err = Stop;

    fn enter(
        &mut self,
        term: &'t CheckedTerm,
        kids: &mut Kids<'_, '_, &'t CheckedTerm>,
    ) -> Result<Entered<OpenTerm<'t>, (Option<String>, Term)>, Stop> {
        Ok(match term {
            CheckedTerm::Reference { target } => {
                Entered::Done((None, (self.keys)(target)?.map_or(Term::Other, Term::Ref)))
            }
            CheckedTerm::Literal {
                value_kind, value, ..
            } => Entered::Done((None, read_literal(*value_kind, value, self.limits)?)),
            CheckedTerm::Aggregate { members, .. } => {
                kids.extend(members);
                Entered::Open(OpenTerm::Aggregate)
            }
            CheckedTerm::Binding { name, value, .. } => {
                kids.push(value);
                Entered::Open(OpenTerm::Binding(name.as_ref()))
            }
            _ => Entered::Done((None, Term::Other)),
        })
    }

    fn exit(
        &mut self,
        open: OpenTerm<'t>,
        kids: &mut [(Option<String>, Term)],
    ) -> Result<(Option<String>, Term), Stop> {
        let mut taken = kids
            .iter_mut()
            .map(|kid| core::mem::replace(kid, (None, Term::Other)));
        Ok(match open {
            OpenTerm::Aggregate => (None, aggregate(taken.collect())),
            OpenTerm::Binding(name) => (
                Some(name.to_owned()),
                taken.next().map_or(Term::Other, |(_, term)| term),
            ),
        })
    }
}

fn read_term<'k>(
    term: &CheckedTerm,
    keys: &'k mut ReadKeys<'k>,
    limits: Limits<'_>,
) -> Result<(Option<String>, Term), Stop> {
    fold(
        &mut ReadTerms {
            keys,
            limits,
            terms: PhantomData,
        },
        term,
    )
}

fn read_nodes(
    package: &CheckedPackageV2,
    limits: Limits<'_>,
) -> Result<Vec<Raw>, OccurrenceRefusal> {
    let graph = wire_graph(package, limits.bounds, limits.storage)?;
    let mut nodes = Vec::new();
    for node in &package.resolved_graph().nodes {
        if CheckedNodeTag::from_wire(&node.node_tag) != Some(CheckedNodeTag::Protocol) {
            continue;
        }
        let key = graph.key(&node.node_id, limits.bounds, limits.storage)?;
        let Some(CheckedNodeKind::Protocol(form)) =
            CheckedNodeKind::decode(CheckedNodeTag::Protocol, &node.semantic_form)
        else {
            return Err(OccurrenceRefusal::Unrecognised {
                node: key,
                member: "semantic_form",
            });
        };
        let CheckedTerm::Application {
            operation,
            arguments,
            ..
        } = &node.body
        else {
            return Err(OccurrenceRefusal::Malformed {
                node: key,
                member: "body",
            });
        };
        let operation =
            serde_json::to_value(operation).map_err(|_| OccurrenceRefusal::Malformed {
                node: key.clone(),
                member: "operation",
            })?;
        let Some(operator) = operation
            .pointer("/member/operator")
            .and_then(serde_json::Value::as_str)
        else {
            return Err(OccurrenceRefusal::Malformed {
                node: key,
                member: "operation",
            });
        };
        let operator = control_operator(&key, form, operator)?;
        let mut lookup = |id: &filament_contract_model::CheckedNodeId| {
            match graph.key(id, limits.bounds, limits.storage) {
                Ok(key) => Ok(Some(key)),
                Err(WireIdError::Stopped(stop)) => Err(stop),
                Err(_) => Ok(None),
            }
        };
        let mut args = Vec::new();
        for argument in arguments {
            if let (Some(name), term) = read_term(argument, &mut lookup, limits)? {
                args.push((name, term));
            }
        }
        nodes.push(Raw {
            form,
            operator,
            path: node
                .declaration
                .as_ref()
                .map(|declaration| {
                    declaration
                        .qualified_name
                        .iter()
                        .map(|part| (**part).to_owned())
                        .collect()
                })
                .unwrap_or_default(),
            key,
            args,
        });
    }
    Ok(nodes)
}

// --- the derivation --------------------------------------------------------

/// The control nodes a control holds: a `repeat`'s `body` and `exhausted`
/// control, a `sequence`'s children, a `choice` case's and a `parallel`
/// branch's body, and an `await`'s inline `event`, `then` and `timeout`. Each is paired with
/// the repeat dimension holding it adds.
fn held<'a>(
    control: &'a Raw,
    limits: Limits<'_>,
) -> Result<Vec<(&'a NodeKey, Option<RepeatDimension>)>, OccurrenceRefusal> {
    let plain =
        |keys: Vec<&'a NodeKey>| keys.into_iter().map(|key| (key, None)).collect::<Vec<_>>();
    Ok(match control.control_operator()? {
        ControlOperator::Sequence => plain(control.references("children")?),
        ControlOperator::Choice => plain(control.record_bodies("cases")?),
        ControlOperator::Parallel => plain(control.record_bodies("branches")?),
        ControlOperator::Await => plain(vec![
            control.reference("event")?,
            control.reference("then")?,
            control.reference("timeout")?,
        ]),
        ControlOperator::Repeat => {
            let maximum = match control.optional("maximum")? {
                Some(term) => {
                    Some(as_integer(term, limits)?.ok_or_else(|| control.malformed("maximum"))?)
                }
                None => None,
            };
            let mut held = vec![(
                control.reference("body")?,
                Some(RepeatDimension::Iteration {
                    repeat: control.key.clone(),
                    upper_exclusive: maximum
                        .as_ref()
                        .map(|maximum| limits.copy(maximum))
                        .transpose()?,
                }),
            )];
            if let Some(exhausted) = control.optional("exhausted")? {
                let (Some(target), Some(value)) = (as_ref(exhausted), maximum) else {
                    return Err(control.malformed("exhausted"));
                };
                held.push((
                    target,
                    Some(RepeatDimension::Exhaustion {
                        repeat: control.key.clone(),
                        value,
                    }),
                ));
            }
            held
        }
        ControlOperator::Check
        | ControlOperator::Send
        | ControlOperator::Receive
        | ControlOperator::Attempt
        | ControlOperator::Effect
        | ControlOperator::Event
        | ControlOperator::Commit
        | ControlOperator::Fence => Vec::new(),
    })
}

fn owner_of(
    control: &Raw,
    nodes: &BTreeMap<&NodeKey, &Raw>,
) -> Result<ControlOwner, OccurrenceRefusal> {
    let channel_end = |end: &'static str| -> Result<ControlOwner, OccurrenceRefusal> {
        let channel = control.reference("channel")?;
        let channel = nodes
            .get(channel)
            .ok_or_else(|| OccurrenceRefusal::UnknownNode {
                node: control.key.clone(),
            })?;
        Ok(ControlOwner::Role(channel.reference(end)?.clone()))
    };
    Ok(match control.control_operator()? {
        ControlOperator::Choice | ControlOperator::Repeat => {
            ControlOwner::Role(control.reference("owner")?.clone())
        }
        ControlOperator::Attempt | ControlOperator::Event | ControlOperator::Commit => {
            ControlOwner::Role(control.reference("role")?.clone())
        }
        ControlOperator::Send => channel_end("from")?,
        ControlOperator::Receive => channel_end("to")?,
        ControlOperator::Effect => {
            let attempt = nodes.get(control.reference("of")?).ok_or_else(|| {
                OccurrenceRefusal::UnknownNode {
                    node: control.key.clone(),
                }
            })?;
            if attempt.operator != Some(ControlOperator::Attempt) {
                return Err(control.malformed("of"));
            }
            ControlOwner::Role(attempt.reference("role")?.clone())
        }
        ControlOperator::Sequence
        | ControlOperator::Parallel
        | ControlOperator::Await
        | ControlOperator::Check
        | ControlOperator::Fence => ControlOwner::Structural,
    })
}

/// The role's optional `model_member` group, read by its wire spelling.
#[ix_trace_rs::string_edge]
fn read_model_member(role: &Raw) -> Result<Option<RoleModelMember>, OccurrenceRefusal> {
    match role.args.iter().find(|(name, _)| name == "model_member") {
        None => Ok(None),
        Some((_, Term::Group(fields))) => {
            let text = |name: &str| match field(fields, name) {
                Some(Term::Text(text)) => Ok(text.clone()),
                _ => Err(role.malformed("model_member")),
            };
            Ok(Some(RoleModelMember {
                package: text("package")?,
                node: text("node")?,
            }))
        }
        Some(_) => Err(role.malformed("model_member")),
    }
}

fn derive(
    nodes: &[Raw],
    limits: Limits<'_>,
) -> Result<Vec<ProtocolOccurrence>, OccurrenceRefusal> {
    let by_key: BTreeMap<&NodeKey, &Raw> = nodes.iter().map(|node| (&node.key, node)).collect();
    let lookup = |from: &Raw, key: &NodeKey| -> Result<&Raw, OccurrenceRefusal> {
        by_key
            .get(key)
            .copied()
            .ok_or_else(|| OccurrenceRefusal::UnknownNode {
                node: from.key.clone(),
            })
    };
    let mut derived = Vec::new();
    for clause in nodes
        .iter()
        .filter(|node| node.form == ProtocolForm::ProtocolClause)
    {
        let mut roles = Vec::new();
        for key in clause.references("roles")? {
            let role = lookup(clause, key)?;
            let replication = match role.group("replication")? {
                [] => RoleReplication::Static,
                fields => {
                    let text = |name: &'static str| match field(fields, name) {
                        Some(Term::Text(text)) => Ok(text.as_str()),
                        _ => Err(role.malformed("replication")),
                    };
                    RoleReplication::Replicated {
                        population: PopulationName::decode(text("population")?.to_owned()),
                        max: field_integer(field(fields, "max"), limits)?
                            .ok_or_else(|| role.malformed("replication"))?,
                        lifetime: RoleLifetime::from_wire(text("lifetime")?)
                            .ok_or_else(|| role.malformed("replication"))?,
                    }
                }
            };
            let model_member = read_model_member(role)?;
            roles.push(RoleSlot {
                key: role.key.clone(),
                path: role.path.clone(),
                model: role.reference("model")?.clone(),
                model_member,
                replication,
            });
        }
        roles.sort_by(|left, right| left.path.cmp(&right.path));

        // Walk the control tree from `run`, outermost repeat first.
        let mut controls = Vec::new();
        let mut seen = BTreeSet::new();
        let mut pending = vec![(clause.reference("run")?.clone(), Vec::new())];
        while let Some((key, dimensions)) = pending.pop() {
            if !seen.insert(key.clone()) {
                continue;
            }
            let control = lookup(clause, &key)?;
            let owner = owner_of(control, &by_key)?;
            for (child, dimension) in held(control, limits)? {
                let mut inner = dimensions
                    .iter()
                    .map(|dimension| copy_dimension(dimension, limits))
                    .collect::<Result<Vec<_>, Stop>>()?;
                inner.extend(dimension);
                pending.push((child.clone(), inner));
            }
            controls.push(ControlEntry {
                key: control.key.clone(),
                path: control.path.clone(),
                operator: control.control_operator()?,
                owner,
                dimensions,
            });
        }
        controls.sort_by(|left, right| left.path.cmp(&right.path));

        let mut compensations = Vec::new();
        for key in clause.references("compensations")? {
            let template = lookup(clause, key)?;
            let attempts = template.group("attempts")?;
            compensations.push(CompensationEntry {
                key: template.key.clone(),
                path: template.path.clone(),
                role: template.reference("role")?.clone(),
                effect: template.reference("forward")?.clone(),
                maximum_attempts: field_integer(field(attempts, "maximum"), limits)?
                    .ok_or_else(|| template.malformed("attempts"))?,
            });
        }
        compensations.sort_by(|left, right| left.path.cmp(&right.path));

        // The requirements: one record for each (kind, subject) the operators
        // of the protocol's nodes imply.
        let mut subjects: Vec<(Vec<String>, SubjectKind, NodeKey)> = Vec::new();
        let mut subject = |node: &Raw, kinds: &[SubjectKind]| {
            for kind in kinds {
                subjects.push((node.path.clone(), *kind, node.key.clone()));
            }
        };
        subject(clause, &[SubjectKind::WorkflowInstance]);
        for role in &roles {
            let replicated = role.replication != RoleReplication::Static;
            let node = lookup(clause, &role.key)?;
            subject(
                node,
                &[SubjectKind::RoleInstance {
                    per_spawned_object: replicated,
                }],
            );
        }
        for entry in &controls {
            let node = lookup(clause, &entry.key)?;
            let kinds: &[SubjectKind] = match entry.operator {
                ControlOperator::Send => &[SubjectKind::Message, SubjectKind::Send],
                ControlOperator::Receive => &[SubjectKind::Receive, SubjectKind::Delivery],
                ControlOperator::Attempt => &[SubjectKind::OperationAttempt],
                ControlOperator::Effect => &[SubjectKind::BusinessEffect],
                ControlOperator::Commit => &[SubjectKind::Commit],
                ControlOperator::Sequence
                | ControlOperator::Choice
                | ControlOperator::Parallel
                | ControlOperator::Repeat
                | ControlOperator::Await
                | ControlOperator::Check
                | ControlOperator::Event
                | ControlOperator::Fence => &[],
            };
            subject(node, kinds);
        }
        for entry in &compensations {
            let node = lookup(clause, &entry.key)?;
            subject(
                node,
                &[
                    SubjectKind::Compensation,
                    SubjectKind::CompensationAttempt,
                    SubjectKind::CompensationEffect,
                ],
            );
        }
        subject(
            lookup(clause, clause.reference("finish")?)?,
            &[SubjectKind::WorkflowClosure],
        );
        subjects.sort();
        subjects.dedup();
        let requirements = subjects
            .into_iter()
            .map(|(_, kind, node)| RuntimeBindingRequirement {
                kind,
                subject: node,
                scope: clause.key.clone(),
            })
            .collect();

        derived.push(ProtocolOccurrence {
            schema: ProtocolOccurrenceSchema {
                workflow: clause.key.clone(),
                roles,
                controls,
                compensations,
            },
            requirements,
        });
    }
    derived.sort_by(|left, right| left.schema.workflow.cmp(&right.schema.workflow));
    Ok(derived)
}

/// Derives the occurrence schema and runtime binding requirements of
/// every local protocol from the in-process protocol nodes (FR-384).
    ///
    /// The result is ordered by protocol clause key and is a function of the
    /// nodes alone: no source text, source position, display string or name
    /// is read for a node's key, and no runtime value is fabricated.
pub fn protocol_occurrence_schemas(
    package: &CheckedPackage,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<ProtocolOccurrence>, OccurrenceRefusal> {
    let limits = Limits { bounds, storage };
    derive(&in_process_nodes(package, limits)?, limits)
}

/// Derives the same result from a package IR's reader admitted (FR-384-AC-3):
/// the schema and requirements equal those of the in-process package.
pub fn protocol_occurrence_schemas_from_read(
    package: &CheckedPackageV2,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<ProtocolOccurrence>, OccurrenceRefusal> {
    let limits = Limits { bounds, storage };
    derive(&read_nodes(package, limits)?, limits)
}

#[cfg(test)]
mod tests {
    use std::error::Error;

    use filament_exact::PathSegment;
    use ix_trace_rs::trace;

    use super::*;
    use crate::term_scan::deep::limits as test_limits;

    fn key(name: &str) -> NodeKey {
        let (bounds, storage) = test_limits();
        fsl_semantics::check::structural_node_key(
            "pkg",
            vec![PathSegment::Text(name.to_owned())],
            0,
            &bounds,
            &storage,
        )
        .expect("a structural key")
    }

    /// Runs `body` under limits generous enough for the test inputs.
    fn with_limits<R>(body: impl FnOnce(Limits<'_>) -> R) -> R {
        let (bounds, storage) = test_limits();
        body(Limits {
            bounds: &bounds,
            storage: &storage,
        })
    }

    fn control(name: &str, operator: ControlOperator, args: Vec<(&str, Term)>) -> Raw {
        Raw {
            key: key(name),
            form: ProtocolForm::Control,
            operator: Some(operator),
            path: vec![name.to_owned()],
            args: args
                .into_iter()
                .map(|(name, term)| (name.to_owned(), term))
                .collect(),
        }
    }

    fn repeat(maximum: Term) -> Raw {
        control(
            "R",
            ControlOperator::Repeat,
            vec![
                ("maximum", Term::List(vec![maximum])),
                ("body", Term::Ref(key("B"))),
                ("exhausted", Term::List(Vec::new())),
            ],
        )
    }

    /// An integer maximum is read; the same digits as text are a malformed
    /// maximum, so a string never passes as an integer (FR-384-AC-2).
    #[trace("FR-384-AC-2", "TC-1064")]
    #[test]
    fn a_string_maximum_is_not_an_integer_maximum() {
        let ok = repeat(Term::Integer(Integer::from(3_i64)));
        let dimensions =
            with_limits(|limits| held(&ok, limits)).expect("an integer maximum is read");
        assert_eq!(
            dimensions
                .into_iter()
                .map(|(_, dimension)| dimension)
                .collect::<Vec<_>>(),
            [Some(RepeatDimension::Iteration {
                repeat: key("R"),
                upper_exclusive: Some(Integer::from(3_i64)),
            })]
        );
        let text = repeat(Term::Text("3".to_owned()));
        assert_eq!(
            with_limits(|limits| held(&text, limits)).err(),
            Some(OccurrenceRefusal::Malformed {
                node: key("R"),
                member: "maximum",
            })
        );
    }

    /// A wire literal is read by its declared kind (FR-384-AC-2).
    #[trace("FR-384-AC-2", "TC-1064")]
    #[test]
    fn a_wire_literal_is_read_by_its_declared_kind() {
        let checked = |value: serde_json::Value| {
            filament_contract_model::CheckedJson::from_serializable(&value).unwrap()
        };
        let three = checked(serde_json::json!(3));
        let digits = checked(serde_json::json!("3"));
        let read = |kind, value: &_| {
            with_limits(|limits| read_literal(kind, value, limits))
                .expect("a literal within bounds")
        };
        assert!(matches!(
            read(LiteralKind::Integer, &three),
            Term::Integer(ref value) if *value == Integer::from(3_i64)
        ));
        assert!(matches!(
            read(LiteralKind::Integer, &digits),
            Term::Integer(ref value) if *value == Integer::from(3_i64)
        ));
        assert!(matches!(read(LiteralKind::String, &digits), Term::Text(ref text) if text == "3"));
        assert!(matches!(read(LiteralKind::String, &three), Term::Other));
    }

    /// An `effect` is owned through the `attempt` it is of; any other node
    /// there is malformed (FR-384-AC-1).
    #[trace("FR-384-AC-1", "TC-1064")]
    #[test]
    fn an_effect_of_a_non_attempt_is_malformed() {
        let check = control("C", ControlOperator::Check, Vec::new());
        let effect = control(
            "E",
            ControlOperator::Effect,
            vec![("of", Term::Ref(key("C")))],
        );
        let nodes: BTreeMap<&NodeKey, &Raw> = [(&check.key, &check)].into_iter().collect();
        assert_eq!(
            owner_of(&effect, &nodes).err(),
            Some(OccurrenceRefusal::Malformed {
                node: key("E"),
                member: "of",
            })
        );
        let role = key("Payer");
        let attempt = control(
            "A",
            ControlOperator::Attempt,
            vec![("role", Term::Ref(role.clone()))],
        );
        let nodes: BTreeMap<&NodeKey, &Raw> = [(&attempt.key, &attempt)].into_iter().collect();
        let effect = control(
            "E",
            ControlOperator::Effect,
            vec![("of", Term::Ref(key("A")))],
        );
        assert_eq!(owner_of(&effect, &nodes), Ok(ControlOwner::Role(role)));
    }

    /// A control node whose operator names no control form is refused with
    /// the node, and an identity failure carries its cause (FR-384-AC-3).
    #[trace("FR-384-AC-3", "TC-1064")]
    #[test]
    fn refusals_name_the_node_and_carry_their_cause() {
        assert_eq!(
            control_operator(&key("X"), ProtocolForm::Control, "teleport"),
            Err(OccurrenceRefusal::Unrecognised {
                node: key("X"),
                member: "operation",
            })
        );
        assert_eq!(
            control_operator(&key("X"), ProtocolForm::Control, "await"),
            Ok(Some(ControlOperator::Await))
        );
        assert_eq!(
            control_operator(&key("X"), ProtocolForm::Role, "role"),
            Ok(None)
        );
        let identity = OccurrenceRefusal::Identity(WireIdError::NoGraph { index: 7 });
        assert_eq!(
            identity.source().map(ToString::to_string),
            Some(WireIdError::NoGraph { index: 7 }.to_string())
        );
    }

    fn clause(roles: Vec<Term>, run: &str) -> Raw {
        Raw {
            key: key("P"),
            form: ProtocolForm::ProtocolClause,
            operator: None,
            path: vec!["P".to_owned()],
            args: vec![
                ("roles".to_owned(), Term::List(roles)),
                ("run".to_owned(), Term::Ref(key(run))),
                ("compensations".to_owned(), Term::List(Vec::new())),
                ("finish".to_owned(), Term::Ref(key("Fin"))),
            ],
        }
    }

    fn sequence(name: &str, children: &[&str]) -> Raw {
        let children = children.iter().map(|child| Term::Ref(key(child))).collect();
        control(
            name,
            ControlOperator::Sequence,
            vec![("children", Term::List(children))],
        )
    }

    fn entries(nodes: &[Raw]) -> Vec<ControlEntry> {
        let mut derived =
            with_limits(|limits| derive(nodes, limits)).expect("a derivable protocol");
        assert_eq!(derived.len(), 1);
        derived.remove(0).schema.controls
    }

    /// The walk is iterative and visits each control once: a chain of 10 000
    /// nested sequences gives 10 000 entries, and a reference cycle gives each
    /// control once (FR-384-AC-14).
    #[trace("FR-384-AC-14", "FR-048-AC-1", "TC-1064", "TC-132")]
    #[test]
    fn a_deep_control_chain_and_a_reference_cycle_each_give_one_entry_per_control() {
        const DEPTH: usize = 10_000;
        let name = |index: usize| format!("S{index}");
        let mut nodes = vec![clause(Vec::new(), "S0")];
        for index in 0..DEPTH - 1 {
            nodes.push(sequence(&name(index), &[&name(index + 1)]));
        }
        nodes.push(control(
            &name(DEPTH - 1),
            ControlOperator::Check,
            Vec::new(),
        ));
        nodes.push(control("Fin", ControlOperator::Check, Vec::new()));
        let chain = entries(&nodes);
        assert_eq!(chain.len(), DEPTH);
        assert!(chain.iter().all(|entry| entry.dimensions.is_empty()));

        let cycle = [
            clause(Vec::new(), "A"),
            sequence("A", &["B"]),
            sequence("B", &["A"]),
            control("Fin", ControlOperator::Check, Vec::new()),
        ];
        assert_eq!(
            entries(&cycle)
                .iter()
                .map(|entry| entry.path.clone())
                .collect::<Vec<_>>(),
            [vec!["A".to_owned()], vec!["B".to_owned()]]
        );
    }

    /// A reference to a node the package does not hold is refused with the
    /// protocol that holds it (FR-384-AC-14).
    #[trace("FR-384-AC-14", "FR-048-AC-1", "TC-1064", "TC-132")]
    #[test]
    fn a_role_naming_an_absent_node_is_refused_as_an_unknown_node_of_the_protocol() {
        let nodes = [
            clause(vec![Term::Ref(key("Ghost"))], "Main"),
            control("Main", ControlOperator::Check, Vec::new()),
            control("Fin", ControlOperator::Check, Vec::new()),
        ];
        assert_eq!(
            with_limits(|limits| derive(&nodes, limits)).err(),
            Some(OccurrenceRefusal::UnknownNode { node: key("P") })
        );
    }
}

#[cfg(test)]
mod stack_safety {
    use filament_exact::PathSegment;
    use fsl_semantics::check::{AggregateTerm, Binding, NodeRef};
    use ix_trace_rs::trace;

    use super::*;
    use crate::term_scan::deep::{
        aggregate_chain, binding_chain, dismantle, id, limits as test_limits, on_small_stack, DEPTH,
    };

    fn key(name: &str) -> NodeKey {
        let (bounds, storage) = test_limits();
        fsl_semantics::check::structural_node_key(
            "pkg",
            vec![PathSegment::Text(name.to_owned())],
            0,
            &bounds,
            &storage,
        )
        .expect("a structural key")
    }

    /// Runs `body` under limits generous enough for the test inputs.
    fn with_limits<R>(body: impl FnOnce(Limits<'_>) -> R) -> R {
        let (bounds, storage) = test_limits();
        body(Limits {
            bounds: &bounds,
            storage: &storage,
        })
    }

    /// A term as text, from the recursion this module's walks replaced.
    fn shape(term: &Term) -> String {
        match term {
            Term::Ref(key) => format!("ref:{key:?}"),
            Term::Integer(integer) => {
                let (bounds, storage) = test_limits();
                let text = integer
                    .to_decimal_text(&bounds, &storage)
                    .expect("an integer within bounds");
                format!("int:{text}")
            }
            Term::Text(text) => format!("text:{text}"),
            Term::List(items) => format!(
                "[{}]",
                items.iter().map(shape).collect::<Vec<_>>().join(",")
            ),
            Term::Group(fields) => format!(
                "{{{}}}",
                fields
                    .iter()
                    .map(|(name, term)| format!("{name}={}", shape(term)))
                    .collect::<Vec<_>>()
                    .join(",")
            ),
            Term::Other => "other".to_owned(),
        }
    }

    /// How many single-member groups and lists `term` nests, found with a loop.
    fn spine(term: &Term) -> usize {
        let mut depth = 0;
        let mut current = term;
        loop {
            current = match current {
                Term::Group(fields) if fields.len() == 1 => &fields[0].1,
                Term::List(items) if items.len() == 1 => &items[0],
                _ => return depth,
            };
            depth += 1;
        }
    }

    /// The recursive form of [`read_term`] this module replaced.
    fn recursive_read(
        term: &CheckedTerm,
        keys: &mut dyn FnMut(&filament_contract_model::CheckedNodeId) -> Option<NodeKey>,
        limits: Limits<'_>,
    ) -> (Option<String>, Term) {
        match term {
            CheckedTerm::Reference { target } => {
                (None, keys(target).map_or(Term::Other, Term::Ref))
            }
            CheckedTerm::Literal {
                value_kind, value, ..
            } => (
                None,
                read_literal(*value_kind, value, limits).expect("a literal within bounds"),
            ),
            CheckedTerm::Aggregate { members, .. } => (
                None,
                aggregate(
                    members
                        .iter()
                        .map(|member| recursive_read(member, keys, limits))
                        .collect(),
                ),
            ),
            CheckedTerm::Binding { name, value, .. } => {
                (Some(name.to_string()), recursive_read(value, keys, limits).1)
            }
            _ => (None, Term::Other),
        }
    }

    fn ordinary() -> CheckedTerm {
        CheckedTerm::aggregate(vec![
            CheckedTerm::binding("a", CheckedTerm::literal_text(id(1), "x")),
            CheckedTerm::binding(
                "b",
                CheckedTerm::aggregate(vec![
                    CheckedTerm::reference(id(2)),
                    CheckedTerm::binding("c", CheckedTerm::literal_integer(id(3), 7)),
                    CheckedTerm::literal_text(id(4), "y"),
                ]),
            ),
            CheckedTerm::binding(
                "d",
                CheckedTerm::aggregate(vec![
                    CheckedTerm::binding("e", CheckedTerm::reference(id(5))),
                    CheckedTerm::binding("f", CheckedTerm::reference(id(6))),
                ]),
            ),
        ])
    }

    /// The walk reads an ordinary term as the recursive form did, and asks
    /// for each reference's key in the same order.
    #[test]
    fn read_term_matches_the_recursive_form() {
        let term = ordinary();
        let (mut asked, mut reference_asked) = (Vec::new(), Vec::new());
        let read = with_limits(|limits| {
            read_term(
                &term,
                &mut |target| {
                    asked.push(target.clone());
                    Ok(Some(key("k")))
                },
                limits,
            )
        })
        .expect("a term within bounds");
        let expected = with_limits(|limits| {
            recursive_read(
                &term,
                &mut |target| {
                    reference_asked.push(target.clone());
                    Some(key("k"))
                },
                limits,
            )
        });
        assert_eq!(read.0, expected.0);
        assert_eq!(shape(&read.1), shape(&expected.1));
        assert_eq!(asked, reference_asked);
        assert_eq!(asked.len(), 3);
    }

    /// A 100,000-deep checked term reads, and the term it reads drops, on a
    /// 512 KiB stack.
    #[test]
    fn read_term_reads_a_deep_term_on_a_small_stack() {
        on_small_stack(|| {
            let leaf = CheckedTerm::literal_text(id(1), "x");
            let term = aggregate_chain(DEPTH, binding_chain(1, "b", leaf));
            let (name, read) = with_limits(|limits| read_term(&term, &mut |_| Ok(None), limits))
                .expect("a term within bounds");
            assert_eq!(name, None);
            assert_eq!(spine(&read), DEPTH);
            drop(read);
            dismantle(term);
        });
    }

    /// A binding chain reads to its innermost value under the outer name.
    #[test]
    fn read_term_reads_a_deep_binding_chain() {
        on_small_stack(|| {
            let term = binding_chain(DEPTH, "b", CheckedTerm::literal_text(id(1), "x"));
            let (name, read) = with_limits(|limits| read_term(&term, &mut |_| Ok(None), limits))
                .expect("a term within bounds");
            assert_eq!(name.as_deref(), Some("b"));
            assert_eq!(shape(&read), "text:x");
            dismantle(term);
        });
    }

    fn member_chain(depth: usize) -> MemberTerm {
        let leaf = MemberTerm::Leaf(LeafTerm::Reference {
            target: NodeRef::Admitted(key("leaf")),
        });
        (0..depth).fold(leaf, |inner, _| {
            MemberTerm::Binding(Binding {
                name: "b".to_owned(),
                value: BindingValue::Aggregate(AggregateTerm {
                    members: vec![inner],
                    temporal_profile: None,
                }),
                binder: None,
            })
        })
    }

    /// The in-process adapter reads an aggregate-valued binding chain as the
    /// recursive form did.
    #[test]
    fn member_term_matches_the_recursive_form() {
        fn recursive(member: &MemberTerm, limits: Limits<'_>) -> (Option<String>, Term) {
            match member {
                MemberTerm::Leaf(value) => {
                    (None, leaf(value, limits).expect("a leaf within bounds"))
                }
                MemberTerm::Group(value) => {
                    (None, group(value, limits).expect("a group within bounds"))
                }
                MemberTerm::Binding(binding) => (
                    Some(binding.name.clone()),
                    match &binding.value {
                        BindingValue::Aggregate(value) => {
                            aggregate(
                                value
                                    .members
                                    .iter()
                                    .map(|member| recursive(member, limits))
                                    .collect(),
                            )
                        }
                        other => flat_binding_value(other, limits).expect("a value within bounds"),
                    },
                ),
            }
        }
        let member = member_chain(3);
        let (name, term) =
            with_limits(|limits| member_term(&member, limits)).expect("a member within bounds");
        let (expected_name, expected) = with_limits(|limits| recursive(&member, limits));
        assert_eq!(name, expected_name);
        assert_eq!(shape(&term), shape(&expected));
    }

    /// A 100,000-deep source member term adapts on a 512 KiB stack.
    #[test]
    fn member_term_adapts_a_deep_member_on_a_small_stack() {
        on_small_stack(|| {
            let member = member_chain(DEPTH);
            let (name, term) =
                with_limits(|limits| member_term(&member, limits)).expect("a member within bounds");
            assert_eq!(name.as_deref(), Some("b"));
            assert_eq!(spine(&term), DEPTH);
            drop(term);
        });
    }

    /// FR-356-AC-8: a 1,000,000-deep term drops on a 512 KiB stack.
    #[trace("FR-356-AC-8")]
    #[test]
    fn term_drops_a_deep_chain_on_a_small_stack() {
        on_small_stack(|| {
            let term = (0..1_000_000).fold(Term::Other, |inner, level| {
                if level % 2 == 0 {
                    Term::List(vec![inner])
                } else {
                    Term::Group(vec![("n".to_owned(), inner)])
                }
            });
            assert_eq!(spine(&term), 1_000_000);
            drop(term);
        });
    }
}
