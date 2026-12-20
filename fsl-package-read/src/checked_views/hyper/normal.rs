// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-940's package normal form, without source expressions or recursive walks.

use super::{malformed, pending, Nodes};
use crate::bare_term::FairnessWork;
use crate::BareClauseRefusal;
use filament_checked::model::hyper::{CopyGenerator, CopyGroup};
use filament_contract_model::{CheckedNodeId, CheckedNodeKind, CheckedTerm, ValueForm};
use filament_semantic_value::fairness::FairnessConstraint;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_semantics::check::{PackageFormulaNode, PackageHyperQuantifier};
use ix_trace_rs::implements;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::mem::{size_of, size_of_val};

pub(super) struct Inputs<'a, 'p> {
    pub(super) nodes: &'a Nodes<'p>,
    pub(super) graph: &'a crate::wire_id::WireGraph,
    /// The admitted kind of a package node.
    pub(super) kind: &'a dyn Fn(&CheckedNodeId) -> Option<CheckedNodeKind>,
}

/// The caller's bounds and live storage owner for one normal form. Bytes are
/// never refunded while the form is built: every reservation stays held until
/// this value is dropped, so repeated encodings and growing unary suffixes
/// hold the same owner's bytes. Cancellation is observed at each admission.
pub(super) struct Budget<'a> {
    /// The caller's value bounds and cancellation handle.
    pub(super) bounds: &'a filament_exact::Bounds,
    /// The caller's live storage owner.
    pub(super) owner: &'a filament_exact::StorageBudget,
    /// Every byte this form admitted so far.
    held: Option<filament_exact::StorageLease>,
    /// The stop a canonical-encoder reservation was refused with: the encoder
    /// reports only that it was denied.
    denied: Option<filament_exact::Stop>,
}

/// A size past every representable byte count.
pub(super) fn unrepresentable() -> BareClauseRefusal {
    filament_exact::Stop::Physical(filament_exact::PhysicalStop::Capacity {
        requested: filament_exact::Needed::Unrepresentable,
    })
    .into()
}

/// The allocator refused `requested_bytes` the owner had already admitted.
pub(super) fn allocation(requested_bytes: usize) -> BareClauseRefusal {
    filament_exact::Stop::Physical(filament_exact::PhysicalStop::Allocation { requested_bytes })
        .into()
}

/// Counts the bytes an encoding writes without holding them.
struct Count(usize);

impl std::io::Write for Count {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        self.0 = self
            .0
            .checked_add(bytes.len())
            .ok_or_else(|| std::io::Error::other("unrepresentable size"))?;
        Ok(bytes.len())
    }
    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

/// A canonical sink that only measures.
struct Discard;

impl filament_canonical::Sink for Discard {
    fn write_bytes(&mut self, _: &[u8]) -> Result<(), filament_canonical::Error> {
        Ok(())
    }
}

impl Budget<'_> {
    /// Observe the caller's cancellation.
    pub(super) fn poll(&self) -> Result<(), BareClauseRefusal> {
        self.bounds.poll().map_err(BareClauseRefusal::Stopped)
    }

    /// Reserve `bytes` on the caller's owner before they are allocated and
    /// hold them with the form's earlier bytes.
    pub(super) fn retain(&mut self, bytes: usize) -> Result<(), BareClauseRefusal> {
        self.poll()?;
        let bytes = u64::try_from(bytes).map_err(|_| unrepresentable())?;
        match &mut self.held {
            Some(lease) => lease.resize(lease.bytes().saturating_add(bytes))?,
            None => self.held = Some(self.owner.reserve(bytes)?),
        }
        Ok(())
    }

    fn json(&mut self, value: &impl serde::Serialize) -> Result<Vec<u8>, BareClauseRefusal> {
        let mut count = Count(0);
        serde_json::to_writer(&mut count, value).map_err(|_| unrepresentable())?;
        self.retain(count.0)?;
        let mut bytes = Vec::new();
        bytes
            .try_reserve_exact(count.0)
            .map_err(|_| allocation(count.0))?;
        serde_json::to_writer(&mut bytes, value).map_err(|_| unrepresentable())?;
        Ok(bytes)
    }
    fn copy(&mut self, bytes: &[u8]) -> Result<Vec<u8>, BareClauseRefusal> {
        self.retain(bytes.len())?;
        Ok(bytes.to_vec())
    }
    fn operands(&mut self, operands: &[u64]) -> Result<Vec<u8>, BareClauseRefusal> {
        let size = operands.len().checked_mul(8).ok_or_else(unrepresentable)?;
        self.retain(size)?;
        Ok(operands
            .iter()
            .flat_map(|operand| operand.to_be_bytes())
            .collect())
    }

    /// The failure of a canonical encoding: the stop a reservation was
    /// refused with, else an encoding of an admitted value that cannot be
    /// written.
    fn encoding_failure(&mut self) -> BareClauseRefusal {
        match self.denied.take() {
            Some(stop) => stop.into(),
            None => crate::bare_term::fault("hyper-normal-form-canonical-encoding").into(),
        }
    }
}

/// The canonical size of a structural comparison, measured without cloning
/// an effective owner or recursively walking a package path.
#[implements("FR-940-AC-82")]
fn comparison_size(
    value: &impl filament_canonical::Encode,
    budget: &mut Budget<'_>,
) -> Result<usize, BareClauseRefusal> {
    budget.poll()?;
    let size = filament_canonical::encode_with_reservation(
        &mut Discard,
        value,
        filament_canonical::Limits::new(u64::MAX),
        budget,
    )
    .map_err(|_| budget.encoding_failure())?;
    usize::try_from(size).map_err(|_| unrepresentable())
}

impl filament_canonical::Reservation for Budget<'_> {
    #[implements("FR-940-AC-82")]
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_canonical::ReservationDenied> {
        self.request(filament_canonical::ReservationRequest::Capacity { bytes })
    }

    #[implements("FR-940-AC-82")]
    fn request(
        &mut self,
        request: filament_canonical::ReservationRequest,
    ) -> Result<(), filament_canonical::ReservationDenied> {
        use filament_canonical::ReservationRequest;
        let admitted = match request {
            ReservationRequest::Initialized { bytes, .. }
            | ReservationRequest::Capacity { bytes } => self.retain(bytes),
            _ => self.poll(),
        };
        match admitted {
            Ok(()) => Ok(()),
            Err(BareClauseRefusal::Stopped(stop)) => {
                self.denied = Some(stop);
                Err(filament_canonical::ReservationDenied)
            }
            Err(_) => Err(filament_canonical::ReservationDenied),
        }
    }
}

impl FairnessWork for Budget<'_> {
    type Error = BareClauseRefusal;

    #[implements("FR-940-AC-82")]
    fn visit(&mut self) -> Result<(), Self::Error> {
        self.poll()
    }

    #[implements("FR-940-AC-82")]
    fn items(&mut self, count: usize) -> Result<(), Self::Error> {
        self.retain(count.saturating_mul(size_of::<FairnessConstraint>()))
    }

    #[implements("FR-940-AC-82")]
    fn text(&mut self, text: &str) -> Result<(), Self::Error> {
        self.retain(text.len())
    }

    #[implements("FR-940-AC-82")]
    fn inspect(&mut self, node: &CheckedNodeId) -> Result<(), Self::Error> {
        comparison_size(node, self).map(drop)
    }

    #[implements("FR-940-AC-82")]
    fn node(&mut self, node: &CheckedNodeId) -> Result<(), Self::Error> {
        self.inspect(node)?;
        self.retain(size_of_val(node.path.as_slice()))
    }

    #[implements("FR-940-AC-82")]
    fn effective(&mut self, owner: &filament_exact::EffectiveId) -> Result<(), Self::Error> {
        let chain = owner.owner_chain();
        self.retain(size_of_val(chain))?;
        for original in chain {
            self.text(original.package())?;
            self.text(original.node())?;
        }
        Ok(())
    }
}

/// Compact in place in written order. Admit the separate identity copy,
/// its sort and its supplied-class comparison before rebuilding the clause.
#[implements("FR-940-AC-82")]
pub(super) fn fairness_set(
    mut constraints: Vec<FairnessConstraint>,
    budget: &mut Budget<'_>,
) -> Result<Vec<FairnessConstraint>, BareClauseRefusal> {
    let mut kept = 0usize;
    let mut bytes = 0usize;
    for index in 0..constraints.len() {
        let size = comparison_size(&constraints[index], budget)?;
        if !constraints[..kept].contains(&constraints[index]) {
            bytes = bytes.saturating_add(size);
            constraints.swap(index, kept);
            kept += 1;
        }
    }
    constraints.truncate(kept);
    budget.retain(bytes.saturating_add(size_of_val(constraints.as_slice())))?;
    Ok(constraints)
}

/// Both inputs retain distinct first occurrences. Equal length and inclusion
/// therefore compare the full sets, independent of their written order.
#[implements("FR-940-AC-82")]
fn same_fairness(
    left: &[FairnessConstraint],
    right: &[FairnessConstraint],
    budget: &mut Budget<'_>,
) -> Result<bool, BareClauseRefusal> {
    if left.len() != right.len() {
        return Ok(false);
    }
    for constraint in left {
        budget.poll()?;
        if !right.contains(constraint) {
            return Ok(false);
        }
    }
    Ok(true)
}

struct NodeBytes<'a>(&'a filament_exact::NodeKey);
impl filament_canonical::Encode for NodeBytes<'_> {
    fn encode_into<S: filament_canonical::Sink + ?Sized>(
        &self,
        writer: &mut filament_canonical::Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        fsl_foundation::node_wire::encode_node_key(self.0, writer)
    }
}

impl Inputs<'_, '_> {
    fn key(
        &self,
        node: &CheckedNodeId,
        claim: &OccurrenceKey,
        budget: &mut Budget<'_>,
    ) -> Result<Vec<u8>, BareClauseRefusal> {
        let key = self
            .graph
            .key(node, budget.bounds, budget.owner)
            .map_err(super::hyper_key(claim))?;
        let size = filament_canonical::encode(
            &mut Discard,
            &NodeBytes(&key),
            filament_canonical::Limits::new(u64::MAX),
        )
        .map_err(|_| malformed(claim))?;
        budget.retain(usize::try_from(size).map_err(|_| unrepresentable())?)?;
        filament_canonical::to_vec(&NodeBytes(&key), filament_canonical::Limits::new(size))
            .map_err(|_| malformed(claim))
    }
}

#[derive(Clone)]
struct Encoded {
    bytes: Vec<u8>,
    associative: Option<(Vec<u8>, Vec<Vec<u8>>)>,
    traces: BTreeSet<usize>,
    opaque: bool,
}

fn encode(
    tag: &[u8],
    parts: &[Vec<u8>],
    budget: &mut Budget<'_>,
) -> Result<Vec<u8>, BareClauseRefusal> {
    segments(tag, parts.iter().map(Vec::as_slice), budget)
}

#[implements("FR-940-AC-84")]
fn segments<'a>(
    tag: &'a [u8],
    parts: impl Iterator<Item = &'a [u8]> + Clone,
    budget: &mut Budget<'_>,
) -> Result<Vec<u8>, BareClauseRefusal> {
    let fields = std::iter::once(tag).chain(parts);
    let size = fields
        .clone()
        .try_fold(0usize, |total, part| {
            total.checked_add(8)?.checked_add(part.len())
        })
        .ok_or_else(unrepresentable)?;
    budget.retain(size)?;
    let mut bytes = Vec::new();
    bytes
        .try_reserve_exact(size)
        .map_err(|_| allocation(size))?;
    for part in fields {
        bytes.extend_from_slice(&u64::try_from(part.len()).unwrap_or(u64::MAX).to_be_bytes());
        bytes.extend_from_slice(part);
    }
    Ok(bytes)
}

#[implements("FR-940-AC-84")]
fn combine(
    tag: Vec<u8>,
    children: Vec<Encoded>,
    associative: bool,
    symmetric: bool,
    budget: &mut Budget<'_>,
) -> Result<Encoded, BareClauseRefusal> {
    let count = children
        .iter()
        .try_fold(0usize, |count, child| {
            count.checked_add(child.traces.len())?.checked_add(
                child
                    .associative
                    .as_ref()
                    .map_or(1, |(_, parts)| parts.len()),
            )
        })
        .ok_or_else(unrepresentable)?;
    budget.retain(count.saturating_mul(std::mem::size_of::<Encoded>()))?;
    let opaque = children.iter().any(|child| child.opaque);
    let traces = children
        .iter()
        .flat_map(|child| child.traces.iter().copied())
        .collect();
    let mut parts = Vec::new();
    for child in children {
        match child.associative {
            Some((own_tag, flattened)) if associative && own_tag == tag => parts.extend(flattened),
            _ => parts.push(child.bytes),
        }
    }
    if associative || symmetric {
        budget.poll()?;
        parts.sort();
    }
    Ok(Encoded {
        bytes: encode(&tag, &parts, budget)?,
        associative: associative.then_some((tag, parts)),
        traces,
        opaque,
    })
}

enum Work<'a> {
    Node(&'a CheckedNodeId),
    Term(&'a CheckedTerm),
    BindLet {
        binder: &'a CheckedNodeId,
        body: &'a CheckedTerm,
    },
    RestoreLocal {
        binder: &'a CheckedNodeId,
        previous: Option<BTreeSet<usize>>,
    },
    Finish {
        tag: Vec<u8>,
        count: usize,
        associative: bool,
        symmetric: bool,
        model_read: bool,
        opaque: bool,
    },
}

/// Whether the wire operation `identity` is `lookup`.
#[ix_trace_rs::string_edge]
fn is_lookup(identity: &str) -> bool {
    identity == "filament.op.model.lookup"
}

/// Argument labels preserve the written owner even for inherited operations.
pub(super) enum HyperNormalSlot {
    Ordinary(usize, usize),
    Argument {
        trace: usize,
        object: String,
        operation: String,
        parameter: String,
    },
}

impl HyperNormalSlot {
    #[implements("FR-940-AC-84")]
    fn normal(
        &self,
        swap: Option<(usize, usize)>,
        budget: &mut Budget<'_>,
        claim: &OccurrenceKey,
    ) -> Result<Encoded, BareClauseRefusal> {
        let &trace = match self {
            Self::Ordinary(_, trace) | Self::Argument { trace, .. } => trace,
        };
        let trace = match swap {
            Some((first, second)) if trace == first => second,
            Some((first, second)) if trace == second => first,
            _ => trace,
        };
        let number = |n| {
            u64::try_from(n)
                .map(u64::to_be_bytes)
                .map_err(|_| malformed(claim))
        };
        let index = number(trace)?;
        budget.retain(size_of::<usize>())?;
        let bytes = match self {
            Self::Ordinary(code, _) => segments(
                b"slot",
                [number(*code)?.as_slice(), index.as_slice()].into_iter(),
                budget,
            )?,
            Self::Argument {
                object,
                operation,
                parameter,
                ..
            } => segments(
                b"argument",
                [
                    index.as_slice(),
                    object.as_bytes(),
                    operation.as_bytes(),
                    parameter.as_bytes(),
                ]
                .into_iter(),
                budget,
            )?,
        };
        Ok(Encoded {
            bytes,
            associative: None,
            traces: BTreeSet::from([trace]),
            opaque: false,
        })
    }
}

#[derive(Clone, Copy)]
enum Scope {
    Atom,
    Conjunct,
}

#[implements("FR-940-AC-84")]
fn local(
    id: &CheckedNodeId,
    body: &CheckedTerm,
    locals: &BTreeMap<&CheckedNodeId, BTreeSet<usize>>,
    scope: Scope,
    budget: &mut Budget<'_>,
    claim: &OccurrenceKey,
) -> Result<Encoded, BareClauseRefusal> {
    let level = super::integer(
        super::group_member(body, "level"),
        budget.bounds,
        budget.owner,
    )?
    .ok_or_else(|| malformed(claim))?;
    let traces = locals.get(id).ok_or_else(|| match scope {
        Scope::Conjunct => malformed(claim),
        Scope::Atom => pending(id, "hyper-local-binder"),
    })?;
    budget.retain(traces.len().saturating_mul(size_of::<Encoded>()))?;
    let level = u64::try_from(level)
        .map_err(|_| malformed(claim))?
        .to_be_bytes();
    Ok(Encoded {
        bytes: encode(b"local", &[budget.copy(&level)?], budget)?,
        associative: None,
        traces: traces.clone(),
        opaque: false,
    })
}

#[implements("FR-176-AC-7", "FR-940-AC-84")]
#[ix_trace_rs::string_edge]
fn expression(
    inputs: &Inputs<'_, '_>,
    root: &CheckedNodeId,
    slots: &BTreeMap<CheckedNodeId, HyperNormalSlot>,
    scope: Scope,
    swap: Option<(usize, usize)>,
    budget: &mut Budget<'_>,
    claim: &OccurrenceKey,
) -> Result<Encoded, BareClauseRefusal> {
    budget.retain(std::mem::size_of::<Work<'_>>())?;
    let mut pending_work = vec![Work::Node(root)];
    let mut values: Vec<Encoded> = Vec::new();
    let mut locals: BTreeMap<&CheckedNodeId, BTreeSet<usize>> = BTreeMap::new();
    while let Some(work) = pending_work.pop() {
        budget.retain(
            std::mem::size_of::<Work<'_>>().saturating_add(std::mem::size_of::<Encoded>()),
        )?;
        match work {
            Work::Node(id) => {
                if let Some(slot) = slots.get(id) {
                    values.push(slot.normal(swap, budget, claim)?);
                    continue;
                }
                let node = inputs.nodes.get(id).ok_or_else(|| malformed(claim))?;
                if matches!((inputs.kind)(id), Some(CheckedNodeKind::Expression(_)))
                    || matches!(node.body, CheckedTerm::Literal { .. })
                {
                    pending_work.push(Work::Term(&node.body));
                } else if (inputs.kind)(id) == Some(CheckedNodeKind::Value(ValueForm::Parameter)) {
                    values.push(local(id, &node.body, &locals, scope, budget, claim)?);
                } else {
                    values.push(Encoded {
                        bytes: encode(b"declaration", &[inputs.key(id, claim, budget)?], budget)?,
                        associative: None,
                        traces: BTreeSet::new(),
                        opaque: false,
                    });
                }
            }
            Work::Term(term) => match term {
                CheckedTerm::Reference { target } => pending_work.push(Work::Node(target)),
                CheckedTerm::Literal {
                    type_id,
                    value_kind,
                    value,
                } => {
                    let bytes = encode(
                        format!("literal:{value_kind:?}").as_bytes(),
                        &[inputs.key(type_id, claim, budget)?, budget.json(value)?],
                        budget,
                    )?;
                    values.push(Encoded {
                        bytes,
                        associative: None,
                        traces: BTreeSet::new(),
                        opaque: false,
                    });
                }
                CheckedTerm::Application {
                    operation,
                    result_type,
                    arguments,
                    ..
                } => {
                    let read = operation.read().map_err(|_| malformed(claim))?;
                    let identity = read.identity;
                    match identity {
                        "filament.op.control.if" if arguments.len() != 3 => {
                            return Err(malformed(claim));
                        }
                        // The ordinary application walk preserves condition,
                        // then and else order and normalizes all three children.
                        "filament.op.control.if" | "filament.op.control.let" => {}
                        _ if identity.starts_with("filament.op.control.")
                            || identity.starts_with("filament.op.collection.") =>
                        {
                            return Err(pending(root, "hyper-normal-form-operation"));
                        }
                        _ => {}
                    }
                    // FR-940's opaque table: `lookup` is opaque, and its mode (the
                    // FR-084 absence result) and type argument are part of its tag.
                    let lookup = is_lookup(identity);
                    if (read.mode.is_some() && !lookup)
                        || !read.laws.is_empty()
                        || !read.leaves.is_empty()
                    {
                        return Err(pending(root, "hyper-normal-form-metadata"));
                    }
                    let mode = match &read.mode {
                        Some(mode) => budget.copy(format!("{mode:?}").as_bytes())?,
                        None => Vec::new(),
                    };
                    let member = match read.member {
                        None => Vec::new(),
                        Some(filament_contract_model::CheckedOperationMember::Field {
                            declaration,
                            name,
                            read_form,
                            population,
                        }) => encode(
                            b"field",
                            &[
                                inputs.key(declaration, claim, budget)?,
                                budget.copy(name.as_bytes())?,
                                format!("{read_form:?}").into_bytes(),
                                match population {
                                    Some(population) => encode(
                                        b"population",
                                        &[inputs.key(population, claim, budget)?],
                                        budget,
                                    )?,
                                    None => Vec::new(),
                                },
                            ],
                            budget,
                        )?,
                        Some(filament_contract_model::CheckedOperationMember::TypeArgument {
                            declaration,
                            alias,
                        }) if lookup
                            || matches!(
                                identity,
                                "filament.op.numeric.convert" | "filament.op.numeric.narrow"
                            ) =>
                        {
                            let alias = match alias {
                                Some(alias) => encode(
                                    b"alias",
                                    &[
                                        budget.copy(alias.package.as_bytes())?,
                                        budget.copy(alias.node.as_bytes())?,
                                    ],
                                    budget,
                                )?,
                                None => Vec::new(),
                            };
                            encode(
                                b"type-argument",
                                &[inputs.key(declaration, claim, budget)?, alias],
                                budget,
                            )?
                        }
                        _ => return Err(pending(root, "hyper-normal-form-member")),
                    };
                    budget.retain(
                        read.constraints
                            .len()
                            .saturating_mul(std::mem::size_of::<Vec<u8>>()),
                    )?;
                    let tag = encode(
                        b"application",
                        &[
                            budget.copy(identity.as_bytes())?,
                            member,
                            mode,
                            inputs.key(result_type, claim, budget)?,
                            encode(
                                b"constraints",
                                &read
                                    .constraints
                                    .iter()
                                    .map(|constraint| {
                                        encode(
                                            format!("{:?}", constraint.kind).as_bytes(),
                                            &[
                                                budget.operands(&constraint.operands)?,
                                                budget.copy(
                                                    constraint
                                                        .family
                                                        .as_deref()
                                                        .unwrap_or_default()
                                                        .as_bytes(),
                                                )?,
                                            ],
                                            budget,
                                        )
                                    })
                                    .collect::<Result<Vec<_>, _>>()?,
                                budget,
                            )?,
                        ],
                        budget,
                    )?;
                    budget.retain(
                        arguments
                            .len()
                            .saturating_mul(std::mem::size_of::<Work<'_>>()),
                    )?;
                    if identity == "filament.op.control.let" {
                        let [CheckedTerm::Binding {
                            binder: Some(binder),
                            value,
                            ..
                        }, body] = arguments.as_slice()
                        else {
                            return Err(malformed(claim));
                        };
                        let declared = inputs.nodes.get(binder).ok_or_else(|| malformed(claim))?;
                        if (inputs.kind)(binder)
                            != Some(CheckedNodeKind::Value(ValueForm::Parameter))
                        {
                            return Err(malformed(claim));
                        }
                        let level = super::integer(
                            super::group_member(&declared.body, "level"),
                            budget.bounds,
                            budget.owner,
                        )?
                        .ok_or_else(|| malformed(claim))?;
                        let level = u64::try_from(level)
                            .map_err(|_| malformed(claim))?
                            .to_be_bytes();
                        let tag = encode(b"let", &[tag, budget.copy(&level)?], budget)?;
                        budget.retain(3_usize.saturating_mul(std::mem::size_of::<Work<'_>>()))?;
                        pending_work.push(Work::Finish {
                            tag,
                            count: 2,
                            associative: false,
                            symmetric: false,
                            model_read: false,
                            opaque: true,
                        });
                        pending_work.push(Work::BindLet { binder, body });
                        pending_work.push(Work::Term(value));
                        continue;
                    }
                    pending_work.push(Work::Finish {
                        tag,
                        count: arguments.len(),
                        associative: matches!(
                            identity,
                            "filament.op.boolean.and" | "filament.op.boolean.or"
                        ),
                        symmetric: identity.ends_with(".eq")
                            || identity.ends_with(".ne")
                            || identity == "filament.op.ieee.numeric_equal",
                        model_read: identity == "filament.op.model.deref",
                        opaque: lookup,
                    });
                    pending_work.extend(arguments.iter().rev().map(Work::Term));
                }
                _ => return Err(pending(root, "hyper-normal-form-term")),
            },
            Work::BindLet { binder, body } => {
                let traces = &values.last().ok_or_else(|| malformed(claim))?.traces;
                budget.retain(
                    2_usize
                        .saturating_mul(std::mem::size_of::<Work<'_>>())
                        .saturating_add(
                            traces.len().saturating_mul(std::mem::size_of::<Encoded>()),
                        ),
                )?;
                let previous = locals.insert(binder, traces.clone());
                pending_work.push(Work::RestoreLocal { binder, previous });
                pending_work.push(Work::Term(body));
            }
            Work::RestoreLocal { binder, previous } => match previous {
                Some(previous) => {
                    locals.insert(binder, previous);
                }
                None => {
                    locals.remove(binder);
                }
            },
            Work::Finish {
                tag,
                count,
                associative,
                symmetric,
                model_read,
                opaque,
            } => finish_work(
                &mut values,
                tag,
                count,
                FinishShape {
                    associative,
                    symmetric,
                    model_read,
                    opaque,
                },
                budget,
                claim,
            )?,
        }
    }
    let [_] = values.as_slice() else {
        return Err(malformed(claim));
    };
    values.pop().ok_or_else(|| malformed(claim))
}

/// Flags governing the normal form of one completed child group.
struct FinishShape {
    associative: bool,
    symmetric: bool,
    model_read: bool,
    opaque: bool,
}

#[implements("FR-940-AC-84")]
fn finish_work(
    values: &mut Vec<Encoded>,
    tag: Vec<u8>,
    count: usize,
    shape: FinishShape,
    budget: &mut Budget<'_>,
    claim: &OccurrenceKey,
) -> Result<(), BareClauseRefusal> {
    let FinishShape {
        associative,
        symmetric,
        model_read,
        opaque,
    } = shape;
    let from = values
        .len()
        .checked_sub(count)
        .ok_or_else(|| malformed(claim))?;
    let children = values.split_off(from);
    let mut value = combine(tag, children, associative, symmetric, budget)?;
    value.opaque |= opaque && !value.traces.is_empty();
    if model_read && value.traces.len() != 1 {
        return Err(malformed(claim));
    }
    values.push(value);
    Ok(())
}

struct EncodedBody {
    bytes: Vec<u8>,
    atoms: Vec<Vec<u8>>,
    opaque: bool,
}

#[implements("FR-940-AC-16", "FR-940-AC-84")]
fn body(
    inputs: &Inputs<'_, '_>,
    formula: &[PackageFormulaNode],
    atoms: &[(usize, filament_exact::NodeKey, usize)],
    slots: &BTreeMap<CheckedNodeId, HyperNormalSlot>,
    swap: Option<(usize, usize)>,
    budget: &mut Budget<'_>,
    claim: &OccurrenceKey,
) -> Result<EncodedBody, BareClauseRefusal> {
    budget.retain(
        formula
            .len()
            .saturating_mul(std::mem::size_of::<Option<Encoded>>()),
    )?;
    budget.retain(atoms.len().saturating_mul(std::mem::size_of::<Encoded>()))?;
    let mut atom_bytes = Vec::new();
    let mut by_index = BTreeMap::new();
    for (at, key, _) in atoms {
        let mut found = None;
        for id in inputs.nodes.keys() {
            budget.poll()?;
            match inputs.graph.key(id, budget.bounds, budget.owner) {
                Ok(read) if read == *key => {
                    found = Some(*id);
                    break;
                }
                Err(crate::wire_id::WireIdError::Stopped(stop)) => return Err(stop.into()),
                Ok(_) | Err(_) => {}
            }
        }
        let id = found.ok_or_else(|| malformed(claim))?;
        let value = expression(inputs, id, slots, Scope::Atom, swap, budget, claim)?;
        atom_bytes.push(budget.copy(&value.bytes)?);
        by_index.insert(*at, value);
    }
    let mut encoded: Vec<Option<Encoded>> = vec![None; formula.len()];
    for (at, node) in formula.iter().enumerate().rev() {
        budget.poll()?;
        let (tag, children, associative, symmetric) = match node {
            PackageFormulaNode::Constant(value) => (
                format!("constant:{value}").into_bytes(),
                Vec::new(),
                false,
                false,
            ),
            PackageFormulaNode::Holds { .. } => {
                let value = by_index.remove(&at).ok_or_else(|| malformed(claim))?;
                encoded[at] = Some(combine(
                    b"holds".to_vec(),
                    vec![value],
                    false,
                    false,
                    budget,
                )?);
                continue;
            }
            PackageFormulaNode::Aggregate { .. } => return Err(malformed(claim)),
            PackageFormulaNode::Not(only) => (b"not".to_vec(), vec![*only], false, false),
            PackageFormulaNode::And(left, right) => {
                (b"and".to_vec(), vec![*left, *right], true, false)
            }
            PackageFormulaNode::Or(left, right) => {
                (b"or".to_vec(), vec![*left, *right], true, false)
            }
            PackageFormulaNode::Implies(left, right) => {
                (b"implies".to_vec(), vec![*left, *right], false, false)
            }
            PackageFormulaNode::Unary {
                operator,
                interval,
                operand,
            } => (
                format!("{operator:?}:{}", interval_tag(interval.as_ref(), budget)?).into_bytes(),
                vec![*operand],
                false,
                false,
            ),
            PackageFormulaNode::Binary {
                operator,
                interval,
                left,
                right,
            } => (
                format!("{operator:?}:{}", interval_tag(interval.as_ref(), budget)?).into_bytes(),
                vec![*left, *right],
                false,
                false,
            ),
        };
        let children = children
            .into_iter()
            .map(|child| {
                encoded
                    .get_mut(child)
                    .and_then(Option::take)
                    .ok_or_else(|| malformed(claim))
            })
            .collect::<Result<Vec<_>, _>>()?;
        encoded[at] = Some(combine(tag, children, associative, symmetric, budget)?);
    }
    let body = encoded
        .first_mut()
        .and_then(Option::take)
        .ok_or_else(|| malformed(claim))?;
    Ok(EncodedBody {
        bytes: body.bytes,
        atoms: atom_bytes,
        opaque: body.opaque,
    })
}

fn exchange(
    plain: &[Vec<u8>],
    swapped: &[Vec<u8>],
    budget: &mut Budget<'_>,
) -> Result<Option<Vec<usize>>, BareClauseRefusal> {
    budget.retain(plain.len().saturating_mul(
        std::mem::size_of::<VecDeque<usize>>() + 2 * std::mem::size_of::<usize>(),
    ))?;
    let mut positions: BTreeMap<&[u8], VecDeque<usize>> = BTreeMap::new();
    for (index, bytes) in plain.iter().enumerate() {
        positions.entry(bytes).or_default().push_back(index);
    }
    let exchange = swapped
        .iter()
        .map(|bytes| positions.get_mut(bytes.as_slice())?.pop_front())
        .collect::<Option<Vec<_>>>();
    let Some(exchange) = exchange else {
        return Ok(None);
    };
    Ok(exchange
        .iter()
        .enumerate()
        .all(|(index, target)| exchange.get(*target) == Some(&index))
        .then_some(exchange))
}

/// One `match` conjunct: its condition node and the slot parameter nodes it
/// reads, with their decoded identities.
pub(super) struct Conjunct<'p> {
    pub(super) root: &'p CheckedNodeId,
    pub(super) slots: BTreeMap<CheckedNodeId, HyperNormalSlot>,
    /// Whether it reads universal variables only (`mu_U`).
    pub(super) universal: bool,
}

/// The identity tag of a formula node's interval. A step interval is plain
/// counts; a timed interval's exact rational ends are written in lowest terms
/// under the form's bounds, so two intervals share a tag only when they are
/// the same interval.
fn interval_tag(
    interval: Option<&filament_checked::model::temporal::CheckedInterval>,
    budget: &Budget<'_>,
) -> Result<String, BareClauseRefusal> {
    use filament_checked::model::temporal::CheckedInterval;
    let spelling = fsl_foundation::diagnostic::Spelling::new(budget.bounds, budget.owner);
    Ok(match interval {
        None => "None".to_owned(),
        Some(CheckedInterval::Steps(steps)) => format!("Some(Steps({steps:?}))"),
        Some(CheckedInterval::Timed(timed)) => {
            let upper = match timed.upper() {
                Some(upper) => format!("Some({})", spelling.rational(upper)?),
                None => "None".to_owned(),
            };
            format!(
                "Some(Timed(TimedInterval {{ lower: {}, lower_closed: {}, upper: {upper}, upper_closed: {} }}))",
                spelling.rational(timed.lower())?,
                timed.lower_closed(),
                timed.upper_closed()
            )
        }
    })
}

pub(super) fn new_budget<'a>(
    bounds: &'a filament_exact::Bounds,
    owner: &'a filament_exact::StorageBudget,
) -> Budget<'a> {
    Budget {
        bounds,
        owner,
        held: None,
        denied: None,
    }
}

/// The normal form of each conjunct's condition (FR-174), under no swap.
#[implements("FR-940-AC-16", "FR-940-AC-84")]
pub(super) fn conjunct_normals(
    inputs: &Inputs<'_, '_>,
    conjuncts: &[Conjunct<'_>],
    claim: &OccurrenceKey,
    budget: &mut Budget<'_>,
) -> Result<Vec<Vec<u8>>, BareClauseRefusal> {
    budget.retain(conjuncts.len().saturating_mul(size_of::<Vec<u8>>()))?;
    conjuncts
        .iter()
        .map(|conjunct| {
            expression(
                inputs,
                conjunct.root,
                &conjunct.slots,
                Scope::Conjunct,
                None,
                budget,
                claim,
            )
            .map(|encoded| encoded.bytes)
        })
        .collect()
}

/// In-place heap sort observes the caller's cancellation at every comparison
/// without changing the ordering relation mid-sort or allocating temporary
/// operand copies.
#[implements("FR-940-AC-84")]
fn sort_operands(operands: &mut [Vec<u8>], budget: &Budget<'_>) -> Result<(), BareClauseRefusal> {
    let less = |a: &[u8], b: &[u8]| {
        budget.poll()?;
        Ok::<_, BareClauseRefusal>(a < b)
    };
    let sift = |heap: &mut [Vec<u8>], mut root: usize| {
        while root < heap.len() / 2 {
            let mut child = root * 2 + 1;
            if child + 1 < heap.len() && less(&heap[child], &heap[child + 1])? {
                child += 1;
            }
            if !less(&heap[root], &heap[child])? {
                break;
            }
            heap.swap(root, child);
            root = child;
        }
        Ok::<_, BareClauseRefusal>(())
    };
    for root in (0..operands.len() / 2).rev() {
        sift(operands, root)?;
    }
    for end in (1..operands.len()).rev() {
        operands.swap(0, end);
        sift(&mut operands[..end], 0)?;
    }
    Ok(())
}

/// The conjunction of the universal conjuncts under `swap`, and whether an
/// opaque node reads a trace variable.
#[implements("FR-940-AC-84")]
fn mu_universal(
    inputs: &Inputs<'_, '_>,
    conjuncts: &[Conjunct<'_>],
    swap: Option<(usize, usize)>,
    budget: &mut Budget<'_>,
    claim: &OccurrenceKey,
) -> Result<(Vec<u8>, bool), BareClauseRefusal> {
    budget.retain(conjuncts.len().saturating_mul(size_of::<Vec<u8>>()))?;
    let mut operands = Vec::with_capacity(conjuncts.len());
    let mut opaque = false;
    for conjunct in conjuncts.iter().filter(|conjunct| conjunct.universal) {
        let encoded = expression(
            inputs,
            conjunct.root,
            &conjunct.slots,
            Scope::Conjunct,
            swap,
            budget,
            claim,
        )?;
        opaque |= encoded.opaque;
        operands.push(encoded.bytes);
    }
    sort_operands(&mut operands, budget)?;
    Ok((encode(b"conjunction", &operands, budget)?, opaque))
}

#[implements("FR-174-AC-5", "FR-940-AC-82", "FR-940-AC-84")]
#[allow(clippy::too_many_arguments)]
pub(super) fn copy_group_with_budget(
    inputs: Inputs<'_, '_>,
    formula: &[PackageFormulaNode],
    atoms: &[(usize, filament_exact::NodeKey, usize)],
    slots: &BTreeMap<CheckedNodeId, HyperNormalSlot>,
    quantifiers: &[PackageHyperQuantifier],
    conjuncts: &[Conjunct<'_>],
    claim: &OccurrenceKey,
    budget: &mut Budget<'_>,
) -> Result<(Vec<u8>, CopyGroup), BareClauseRefusal> {
    budget.retain(
        quantifiers.len().saturating_mul(
            std::mem::size_of::<CopyGenerator>() + 4 * std::mem::size_of::<usize>(),
        ),
    )?;
    let EncodedBody {
        bytes: plain,
        atoms: atom_bytes,
        opaque,
    } = body(&inputs, formula, atoms, slots, None, budget, claim)?;
    // FR-174 "Copy-swap detection": a swap must leave `mu_U` equal as well.
    let (plain_mu, mu_opaque) = mu_universal(&inputs, conjuncts, None, budget, claim)?;
    let opaque = opaque || mu_opaque;
    if opaque {
        return Ok((
            plain,
            fsl_semantics::check::package_copy_group(Vec::new(), Vec::new()),
        ));
    }
    let mut classes: Vec<Vec<usize>> = Vec::new();
    let mut generators = Vec::new();
    for later in 0..quantifiers.len() {
        budget.retain(quantifiers[later].variable.len())?;
        let mut joined = false;
        for class in &mut classes {
            budget.poll()?;
            let Some(&earlier) = class.last() else {
                return Err(malformed(claim));
            };
            let first = &quantifiers[earlier];
            let second = &quantifiers[later];
            budget.poll()?;
            if first.alias != second.alias
                || !same_fairness(&first.fairness, &second.fairness, budget)?
            {
                continue;
            }
            let EncodedBody {
                bytes: swapped,
                atoms: swapped_atoms,
                ..
            } = body(
                &inputs,
                formula,
                atoms,
                slots,
                Some((earlier, later)),
                budget,
                claim,
            )?;
            budget.poll()?;
            if swapped != plain {
                continue;
            }
            let (swapped_mu, _) =
                mu_universal(&inputs, conjuncts, Some((earlier, later)), budget, claim)?;
            budget.poll()?;
            if swapped_mu != plain_mu {
                continue;
            }
            let Some(atoms) = exchange(&atom_bytes, &swapped_atoms, budget)? else {
                continue;
            };
            generators.push(fsl_semantics::check::package_copy_generator(
                earlier, later, atoms,
            ));
            class.push(later);
            joined = true;
            break;
        }
        if !joined {
            classes.push(vec![later]);
        }
    }
    Ok((
        plain,
        fsl_semantics::check::package_copy_group(
            classes
                .into_iter()
                .filter(|class| class.len() >= 2)
                .map(|class| {
                    class
                        .into_iter()
                        .map(|index| quantifiers[index].variable.clone())
                        .collect()
                })
                .collect(),
            generators,
        ),
    ))
}
#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[trace("FR-940-AC-84")]
    #[test]
    fn argument_identity_preserves_segments_and_swaps_only_the_trace() {
        let (bounds, owner) = crate::term_scan::deep::limits();
        let root: CheckedNodeId = serde_json::from_value(serde_json::json!({
            "package": "test", "path": ["claim"], "ordinal": 0
        }))
        .unwrap();
        let graph = crate::wire_id::WireGraph::new([&root], &bounds, &owner).unwrap();
        let claim = OccurrenceKey::new(
            graph.key(&root, &bounds, &owner).unwrap(),
            crate::exact::origin("claim", 0, &bounds, &owner).unwrap(),
        );
        let mut budget = new_budget(&bounds, &owner);
        let ordinary = HyperNormalSlot::Ordinary(1, 0)
            .normal(None, &mut budget, &claim)
            .unwrap();
        assert_eq!(
            ordinary.bytes,
            encode(
                b"slot",
                &[1_u64.to_be_bytes().to_vec(), 0_u64.to_be_bytes().to_vec()],
                &mut budget
            )
            .unwrap()
        );
        let argument =
            |trace, object: &str, operation: &str, parameter: &str| HyperNormalSlot::Argument {
                trace,
                object: object.into(),
                operation: operation.into(),
                parameter: parameter.into(),
            };
        let left = argument(0, "AB", "C", "DE");
        let swapped = left.normal(Some((0, 1)), &mut budget, &claim).unwrap();
        assert_eq!(swapped.traces, BTreeSet::from([1]));
        assert_eq!(
            swapped.bytes,
            argument(1, "AB", "C", "DE")
                .normal(None, &mut budget, &claim)
                .unwrap()
                .bytes
        );
        for other in [
            left,
            argument(1, "A", "BC", "DE"),
            argument(1, "AB", "CD", "E"),
            HyperNormalSlot::Ordinary(2, 1),
        ] {
            assert_ne!(
                swapped.bytes,
                other.normal(None, &mut budget, &claim).unwrap().bytes
            );
        }
    }

    /// A live storage owner of `bound` bytes.
    fn owner_of(bound: u64) -> filament_exact::StorageBudget {
        filament_exact::StorageBudget::new(filament_exact::StorageClass::Workspace, bound)
    }

    fn workspace_stop(refusal: &BareClauseRefusal) -> bool {
        matches!(
            refusal,
            BareClauseRefusal::Stopped(filament_exact::Stop::Physical(
                filament_exact::PhysicalStop::WorkspaceLimit { .. }
            ))
        )
    }

    /// The normal forms and the swap hold every byte they admit on the
    /// caller's owner until the form's budget is dropped: an owner one byte
    /// below those held bytes stops the same run, an owner of exactly those
    /// bytes admits it, and nothing stays held afterwards.
    #[trace("FR-940-AC-84")]
    #[test]
    fn argument_normals_and_swap_hold_their_bytes_on_the_callers_owner() {
        let (bounds, owner) = crate::term_scan::deep::limits();
        let root: CheckedNodeId = serde_json::from_value(serde_json::json!({
            "package": "test", "path": ["claim"], "ordinal": 0
        }))
        .unwrap();
        let graph = crate::wire_id::WireGraph::new([&root], &bounds, &owner).unwrap();
        let claim = OccurrenceKey::new(
            graph.key(&root, &bounds, &owner).unwrap(),
            crate::exact::origin("claim", 0, &bounds, &owner).unwrap(),
        );
        let nodes = BTreeMap::new();
        let rows = [1, 0].map(|trace| Conjunct {
            root: &root,
            slots: BTreeMap::from([(
                root.clone(),
                HyperNormalSlot::Argument {
                    trace,
                    object: "C".into(),
                    operation: "setTo".into(),
                    parameter: "n".into(),
                },
            )]),
            universal: true,
        });
        let quantifiers = ["a", "b"].map(|variable| PackageHyperQuantifier {
            variable: variable.to_owned(),
            kind: fsl_forms::QuantifierKind::Forall,
            alias: "M".into(),
            fairness: vec![],
        });
        let run = |budget: &mut Budget<'_>, swaps: bool| {
            let inputs = Inputs {
                nodes: &nodes,
                graph: &graph,
                kind: &|_| None,
            };
            let normals = conjunct_normals(&inputs, &rows, &claim, budget)?;
            assert_ne!(normals[0], normals[1]);
            if swaps {
                let (_, group) = copy_group_with_budget(
                    inputs,
                    &[PackageFormulaNode::Constant(true)],
                    &[],
                    &BTreeMap::new(),
                    &quantifiers,
                    &rows,
                    &claim,
                    budget,
                )?;
                assert_eq!(group.generators().len(), 1);
            }
            Ok::<_, BareClauseRefusal>(())
        };
        for swaps in [false, true] {
            let funded = owner_of(1 << 20);
            let mut budget = new_budget(&bounds, &funded);
            run(&mut budget, swaps).unwrap();
            let held = funded.live();
            assert!(held > 0, "the run holds the bytes it admitted");
            drop(budget);
            assert_eq!(funded.live(), 0, "dropping the form releases its bytes");

            let exact = owner_of(held);
            run(&mut new_budget(&bounds, &exact), swaps).unwrap();
            assert_eq!(exact.live(), 0);

            let short = owner_of(held - 1);
            let error = run(&mut new_budget(&bounds, &short), swaps).unwrap_err();
            assert!(workspace_stop(&error), "{error:?}");
            assert_eq!(short.live(), 0);
        }
    }

    /// The caller's cancellation stops a normal form as a stop, not as a
    /// finding about the clause.
    #[trace("FR-940-AC-84")]
    #[test]
    fn a_cancelled_caller_stops_the_normal_form() {
        let (bounds, owner) = crate::term_scan::deep::limits();
        let root: CheckedNodeId = serde_json::from_value(serde_json::json!({
            "package": "test", "path": ["claim"], "ordinal": 0
        }))
        .unwrap();
        let graph = crate::wire_id::WireGraph::new([&root], &bounds, &owner).unwrap();
        let claim = OccurrenceKey::new(
            graph.key(&root, &bounds, &owner).unwrap(),
            crate::exact::origin("claim", 0, &bounds, &owner).unwrap(),
        );
        bounds
            .cancel()
            .cancel(filament_exact::CancelCause::Requested);
        let mut budget = new_budget(&bounds, &owner);
        assert!(matches!(
            HyperNormalSlot::Ordinary(1, 0).normal(None, &mut budget, &claim),
            Err(BareClauseRefusal::Stopped(
                filament_exact::Stop::Cancelled {
                    cause: filament_exact::CancelCause::Requested
                }
            ))
        ));
    }

    #[trace("FR-940-AC-82")]
    #[test]
    #[allow(
        clippy::disallowed_methods,
        reason = "synthetic admitted operation identity"
    )]
    fn fairness_deduplication_and_swaps_use_the_callers_owner() {
        use filament_semantic_value::fairness::{
            FairnessGranularity, FairnessKind, FairnessOperation,
        };
        let (bounds, owner) = crate::term_scan::deep::limits();
        let original =
            crate::exact::original_key("test", "ConfigVersion", &bounds, &owner).unwrap();
        let effective = crate::exact::effective_id(None, original, &bounds, &owner).unwrap();
        let x = FairnessConstraint::new(
            FairnessKind::Weak,
            FairnessOperation::new(effective.clone(), "step".into()),
            FairnessGranularity::Whole,
        );
        let y = FairnessConstraint::new(
            FairnessKind::Strong,
            FairnessOperation::new(effective, "attemptUpdate".into()),
            FairnessGranularity::Each,
        );
        let mut budget = new_budget(&bounds, &owner);
        let xy = fairness_set(vec![x.clone(), y.clone(), x.clone()], &mut budget)
            .expect("first occurrences");
        let yx = vec![y, x];
        assert_eq!(
            xy.iter().rev().collect::<Vec<_>>(),
            yx.iter().collect::<Vec<_>>()
        );
        assert!(same_fairness(&xy, &yx, &mut budget).expect("permutation"));
        assert!(!same_fairness(&xy, &yx[..1], &mut budget).expect("unequal sets"));
        let empty = owner_of(0);
        let error = fairness_set(xy, &mut new_budget(&bounds, &empty)).unwrap_err();
        assert!(workspace_stop(&error), "{error:?}");
    }

    /// Atom-free formulas still hold every repeated encoding and swap on
    /// the caller's owner.
    #[trace("FR-940-AC-16")]
    #[test]
    fn atom_free_formulas_and_swap_trials_share_the_callers_owner() {
        let (bounds, owner) = crate::term_scan::deep::limits();
        let root: CheckedNodeId = serde_json::from_value(serde_json::json!({
            "package": "test", "path": ["claim"], "ordinal": 0
        }))
        .expect("node id");
        let graph = crate::wire_id::WireGraph::new([&root], &bounds, &owner).expect("graph");
        let claim = OccurrenceKey::new(
            graph.key(&root, &bounds, &owner).expect("key"),
            crate::exact::origin("claim", 0, &bounds, &owner).expect("origin"),
        );
        let nodes = BTreeMap::new();
        let slots = BTreeMap::new();
        let run = |depth: usize, copies: usize, storage: &filament_exact::StorageBudget| {
            let mut formula: Vec<_> = (0..depth)
                .map(|at| PackageFormulaNode::Not(at + 1))
                .collect();
            formula.push(PackageFormulaNode::Constant(true));
            let quantifiers: Vec<_> = (0..copies)
                .map(|at| PackageHyperQuantifier {
                    variable: format!("t{at}"),
                    kind: fsl_forms::QuantifierKind::Forall,
                    alias: "M".to_owned(),
                    fairness: Vec::new(),
                })
                .collect();
            copy_group_with_budget(
                Inputs {
                    nodes: &nodes,
                    graph: &graph,
                    kind: &|_| None,
                },
                &formula,
                &[],
                &slots,
                &quantifiers,
                &[],
                &claim,
                &mut new_budget(&bounds, storage),
            )
        };
        let (_, group) = run(0, 2, &owner_of(1 << 20)).expect("a small atom-free swap admits");
        assert_eq!(group.classes(), [vec!["t0".to_owned(), "t1".to_owned()]]);
        assert_eq!(group.generators().len(), 1);
        assert!(
            run(64, 1, &owner_of(1 << 20)).is_ok(),
            "the formula itself is valid"
        );
        let small = owner_of(10_000);
        let error = run(64, 1, &small).expect_err("the owner bounds the normal form");
        assert!(workspace_stop(&error), "{error:?}");
        assert_eq!(small.live(), 0);
    }

    /// Encoding reserves its complete size on the caller's owner before it
    /// allocates, and holds nothing when the owner cannot admit it.
    #[trace("FR-940-AC-16")]
    #[test]
    fn encoding_reserves_the_complete_size_before_allocating() {
        let (bounds, _) = crate::term_scan::deep::limits();
        let short = owner_of(8);
        let error = encode(b"x", &[], &mut new_budget(&bounds, &short)).unwrap_err();
        assert!(workspace_stop(&error), "{error:?}");
        assert_eq!(short.live(), 0);
        let exact = owner_of(9);
        let mut budget = new_budget(&bounds, &exact);
        assert_eq!(
            encode(b"x", &[], &mut budget).expect("exact bound").len(),
            9
        );
        assert_eq!(exact.live(), 9);
        drop(budget);
        assert_eq!(exact.live(), 0);
    }
}
