// SPDX-License-Identifier: AGPL-3.0-or-later
//! The FSpec FR-418 JSON of a task-product `ZoneCertificate` (AC-6 to AC-11).
//!
//! Only the members a task-product certificate carries are written and read:
//! `identity`, `scale`, `bounds`, `nodes`, `edges`, `initials`,
//! `admitted` and `task_product`. A certificate with another member is
//! refused, never written partially.
//! A no-release source certificate supplies its original timed-source context
//! to name every LU clock with the owner's canonical `clock_place` encoding.
//! Source guard parts, horizon fragments and delay-only edges are retained.
//!
//! The wire `admitted` is `{start, edges}`: the path of certificate edges the
//! witness follows. The typed witness also names its divergent target, which
//! the wire does not carry, so it is recovered canonically: when the last
//! edge ends at a node some earlier edge of the list leaves, the smallest
//! closed suffix is the cycle and the rest the path; otherwise the list is
//! the path to a quiescent node. A producer writes only witnesses this
//! reading returns unchanged. This canonical decode is the v1 reading until
//! FR-418 gives `admitted` an explicit `target` member.
//!
//! Reference-bearing certificates supply the original package-bound codec.

use filament_checked::model::task::ClockOp;
use filament_exact::Integer;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{PlaceConstraint, TimedSystem};
use fsl_replay_base::reference_codec::ReferenceScopeExt as _;
use ix_trace_rs::implements;
use serde_json::{Map, Value};

use super::{CertEdge, CertNode, DivergenceWitness, DivergentTarget, ZoneCertificate};
use crate::certificate::task_product::{
    child, member, read_task_transition_template, refuse, source_transition,
    source_transition_wire, TaskProductCertificate, TaskProductShapeReason,
    TaskProductShapeRefusal, TaskTransitionTemplate, TaskTransitionTemplateWire, WireResources,
};
use crate::certificate::zone::LuBounds;
use crate::reference_codec::{ZoneCertificateReferenceError, ZoneCertificateWireError};
use crate::shared_wire::DbmBound;

mod arguments;
mod banks;
use banks::Names;

fn native_edge_wire(edge: &CertEdge, source: bool) -> Result<Value, ZoneCertificateWireError> {
    match (&edge.transition, &edge.task_transition) {
        (Some(transition), None) => {
            source_transition_wire(transition).map_err(ZoneCertificateWireError::Transition)
        }
        (None, Some(template)) => template
            .to_wire()
            .map_err(ZoneCertificateWireError::Transition),
        (None, None) if source && edge.part.is_none() => Ok(Value::Null),
        _ => Err(ZoneCertificateWireError::Unsupported("edges")),
    }
}

type EdgeTransitions = (
    Option<filament_semantic_value::model_transition::ModelTransition>,
    Option<TaskTransitionTemplate>,
);

fn native_edge_read(
    value: &Value,
    pointer: &str,
    source: bool,
) -> Result<EdgeTransitions, ZoneCertificateWireError> {
    if value.get("type").and_then(Value::as_str) == Some("task-transition-template") {
        Ok((None, Some(read_task_transition_template(value, pointer)?)))
    } else if value.is_null() && source {
        Ok((None, None))
    } else {
        Ok((Some(source_transition(value, pointer)?), None))
    }
}

#[implements("FR-230-AC-78")]
fn source_names<'a, 's, 'm, 'c, E: From<ZoneCertificateWireError>>(
    source: &'a TimedSystem<'s, 'm>,
    ctx: &'a EvalContext<'c>,
    resources: &mut WireResources<'_, '_, '_, '_, '_, E>,
) -> Result<Names<'a, 's, 'm, 'c>, E> {
    if source.has_nested_banks() {
        return Ok(Names::Nested(source, ctx));
    }
    let mut names = resources.vec(source.places().len(), "/bounds")?;
    for place in 0..source.places().len() {
        let at = resources.child("/bounds", place)?;
        names.push(
            resources
                .clock_name(source, place, &at)?
                .ok_or(ZoneCertificateWireError::Unspelled)?,
        );
    }
    Ok(Names::Flat(names, source))
}

/// A context-free read or write's result, or the kernel stop it met: the
/// error it returned beside a held stop is only that stop's carrier.
fn held<T, E: From<ZoneCertificateWireError>>(
    result: Result<T, E>,
    resources: &mut WireResources<'_, '_, '_, '_, '_, E>,
) -> Result<T, E> {
    match resources.held_stop() {
        Some(stop) => Err(banks::stopped(resources, "", stop)),
        None => result,
    }
}

/// An LU bound is a non-strict DbmBound.
fn read_lu<E: From<TaskProductShapeRefusal>>(
    value: &Value,
    at: &str,
    resources: &mut WireResources<'_, '_, '_, '_, '_, E>,
) -> Result<Option<Integer>, E> {
    if value.is_object() {
        let row = resources.object(value, at, &DbmBound::MEMBERS, &[])?;
        let strict_at = resources.child(at, "strict")?;
        resources.poll(&strict_at)?;
        if member(row, "strict") != &Value::Bool(false) {
            return refuse(&strict_at, TaskProductShapeReason::NotCanonical).map_err(Into::into);
        }
    }
    resources
        .bound(value, at)
        .map(|bound| bound.map(|(bound, _)| bound))
}

fn op_text(op: ClockOp) -> &'static str {
    match op {
        ClockOp::Less => "<",
        ClockOp::LessOrEqual => "<=",
        ClockOp::Equal => "=",
        ClockOp::GreaterOrEqual => ">=",
        ClockOp::Greater => ">",
    }
}

#[ix_trace_rs::string_edge]
fn read_constraint<E: From<TaskProductShapeRefusal>>(
    value: &Value,
    at: &str,
    resources: &mut WireResources<'_, '_, '_, '_, '_, E>,
) -> Result<PlaceConstraint, E> {
    let row = resources.object(value, at, &["place", "operator", "bound"], &[])?;
    let operator_at = resources.child(at, "operator")?;
    resources.poll(&operator_at)?;
    let op = match member(row, "operator").as_str() {
        Some("<") => ClockOp::Less,
        Some("<=") => ClockOp::LessOrEqual,
        Some("=") => ClockOp::Equal,
        Some(">=") => ClockOp::GreaterOrEqual,
        Some(">") => ClockOp::Greater,
        _ => {
            return refuse(
                &child(at, "operator"),
                TaskProductShapeReason::UnknownVariant,
            )
            .map_err(Into::into);
        }
    };
    let place_at = resources.child(at, "place")?;
    let bound_at = resources.child(at, "bound")?;
    let place = usize::try_from(resources.count(member(row, "place"), &place_at)?)
        .map_err(|_| TaskProductShapeRefusal {
            pointer: child(at, "place"),
            reason: TaskProductShapeReason::NotCanonical,
        })
        .map_err(E::from)?;
    Ok(PlaceConstraint::new(
        place,
        op,
        resources.rational(member(row, "bound"), &bound_at)?,
    ))
}

/// The FSpec FR-418 JSON of a task-product zone certificate, written and read at
/// the certificate rank over the checker's own zones.
pub trait ZoneCertificateWire<O>: Sized {
    /// Write all source/template reference arms with the original package codec.
    /// The optional timed source retains its existing clock-place authority.
    ///
    /// # Errors
    /// Retains certificate shape, reference, resource and cancellation failures.
    #[expect(
        clippy::result_large_err,
        reason = "FR-277-AC-13 forbids allocation after a denied scalar reservation or checked overflow; preserve the inline ZoneCertificateReferenceError, including nested TaskProduct reference denials."
    )]
    fn to_wire_with_references(
        &self,
        identity: Value,
        source: Option<(&TimedSystem<'_, '_>, &EvalContext<'_>)>,
        references: &mut crate::ReferenceScope<'_, '_, '_, '_>,
    ) -> Result<Value, ZoneCertificateReferenceError>;

    /// Restore canonical native reference texts before building certificate edges.
    /// Subsequent semantic certificate checks remain necessary.
    ///
    /// # Errors
    /// Retains certificate shape, reference, resource and cancellation failures.
    #[expect(
        clippy::result_large_err,
        reason = "FR-277-AC-13 forbids allocation after a denied scalar reservation or checked overflow; preserve the inline ZoneCertificateReferenceError, including nested TaskProduct reference denials."
    )]
    fn from_wire_with_references(
        value: &Value,
        obligation: O,
        source: Option<(&TimedSystem<'_, '_>, &EvalContext<'_>)>,
        references: &mut crate::ReferenceScope<'_, '_, '_, '_>,
    ) -> Result<(Self, Value), ZoneCertificateReferenceError>;

    /// The certificate's wire value, `identity` the structural identity of
    /// the obligation it proves (FR-412).
    ///
    /// # Errors
    ///
    /// [`ZoneCertificateWireError`] when a member lies outside the
    /// task-product form or a value has no spelling.
    fn to_wire(&self, identity: Value) -> Result<Value, ZoneCertificateWireError>;

    /// Writes source LU bounds with the original clock-place identities and
    /// preserves source guard fragments. No clock identity is inferred from bytes.
    ///
    /// # Errors
    /// Returns a shape or spelling refusal when the source context does not fit.
    fn to_wire_with_source(
        &self,
        identity: Value,
        source: &TimedSystem<'_, '_>,
        ctx: &EvalContext<'_>,
    ) -> Result<Value, ZoneCertificateWireError>;

    /// Reads a task-product certificate proving `obligation`; the wire's
    /// `identity` is returned for the caller to compare with the item's.
    ///
    /// # Errors
    ///
    /// [`ZoneCertificateWireError`] naming the first offence.
    fn from_wire(value: &Value, obligation: O) -> Result<(Self, Value), ZoneCertificateWireError>;

    /// Reads source bounds against the original source's complete clock layout.
    /// Every state/clock row must be present in canonical order; differing rows
    /// cannot silently collapse to one global bound.
    ///
    /// # Errors
    /// Returns the first malformed row or a source-context mismatch.
    fn from_wire_with_source(
        value: &Value,
        obligation: O,
        source: &TimedSystem<'_, '_>,
        ctx: &EvalContext<'_>,
    ) -> Result<(Self, Value), ZoneCertificateWireError>;
}

impl<O> ZoneCertificateWire<O> for ZoneCertificate<O> {
    #[implements("FR-277-AC-14")]
    fn to_wire_with_references(
        &self,
        identity: Value,
        source: Option<(&TimedSystem<'_, '_>, &EvalContext<'_>)>,
        references: &mut crate::ReferenceScope<'_, '_, '_, '_>,
    ) -> Result<Value, ZoneCertificateReferenceError> {
        references.carrier(
            #[expect(clippy::result_large_err, reason = "FR-277-AC-13 forbids allocation after a denied scalar reservation or checked overflow; preserve the inline ZoneCertificateReferenceError, including nested TaskProduct reference denials.")]
            |references| write_references(self, identity, source, references),
        )
    }

    fn from_wire_with_references(
        value: &Value,
        obligation: O,
        source: Option<(&TimedSystem<'_, '_>, &EvalContext<'_>)>,
        references: &mut crate::ReferenceScope<'_, '_, '_, '_>,
    ) -> Result<(ZoneCertificate<O>, Value), ZoneCertificateReferenceError> {
        let mut resources = WireResources::new(references, Into::into, Into::into);
        let names = source
            .map(
                #[expect(clippy::result_large_err, reason = "FR-277-AC-13 forbids allocation after a denied scalar reservation or checked overflow; preserve the inline ZoneCertificateReferenceError, including nested TaskProduct reference denials.")]
                |(source, ctx)| source_names(source, ctx, &mut resources),
            )
            .transpose()?;
        let task_product = value
            .get("task_product")
            .map(|member| {
                resources
                    .references
                    .as_deref_mut()
                    .expect("reference context")
                    .resource_member("task_product", |r| {
                        crate::certificate::task_product::task_product_from_wire_with_references(
                            member, r,
                        )
                    })
            })
            .transpose()?;
        let read = read_wire(
            value,
            obligation,
            names.as_ref(),
            task_product,
            &mut resources,
            #[expect(
                clippy::result_large_err,
                reason = "FR-277-AC-13 forbids allocation after a denied scalar reservation or checked overflow; preserve the inline ZoneCertificateReferenceError, including nested TaskProduct reference denials."
            )]
            |resources, value, pointer| {
                if value.get("type").and_then(Value::as_str) == Some("task-transition-template") {
                    Ok((
                        None,
                        Some(
                            resources
                                .references
                                .as_deref_mut()
                                .expect("reference context")
                                .resource_suffix(pointer, |references| {
                                    references.restore_task_template(value)
                                })?,
                        ),
                    ))
                } else if value.is_null() && source.is_some() {
                    Ok((None, None))
                } else {
                    Ok((
                        Some(
                            resources
                                .references
                                .as_deref_mut()
                                .expect("reference context")
                                .resource_suffix(pointer, |references| {
                                    references.restore_task_transition(value)
                                })?,
                        ),
                        None,
                    ))
                }
            },
        );
        held(read, &mut resources)
    }

    fn to_wire(&self, identity: Value) -> Result<Value, ZoneCertificateWireError> {
        let mut resources = WireResources::legacy(Into::into);
        let written = write_wire(self, identity, None, None, &mut resources, |_, edge, _| {
            native_edge_wire(edge, false)
        });
        held(written, &mut resources)
    }

    fn to_wire_with_source(
        &self,
        identity: Value,
        source: &TimedSystem<'_, '_>,
        ctx: &EvalContext<'_>,
    ) -> Result<Value, ZoneCertificateWireError> {
        let mut resources = WireResources::legacy(Into::into);
        let names = held(source_names(source, ctx, &mut resources), &mut resources)?;
        let written = write_wire(
            self,
            identity,
            Some(&names),
            None,
            &mut resources,
            |_, edge, _| native_edge_wire(edge, true),
        );
        held(written, &mut resources)
    }

    fn from_wire(
        value: &Value,
        obligation: O,
    ) -> Result<(ZoneCertificate<O>, Value), ZoneCertificateWireError> {
        let mut resources = WireResources::legacy(Into::into);
        let read = read_wire(
            value,
            obligation,
            None,
            None,
            &mut resources,
            |_, value, pointer| native_edge_read(value, pointer, false),
        );
        held(read, &mut resources)
    }

    fn from_wire_with_source(
        value: &Value,
        obligation: O,
        source: &TimedSystem<'_, '_>,
        ctx: &EvalContext<'_>,
    ) -> Result<(ZoneCertificate<O>, Value), ZoneCertificateWireError> {
        let mut resources = WireResources::legacy(Into::into);
        let names = held(source_names(source, ctx, &mut resources), &mut resources)?;
        let read = read_wire(
            value,
            obligation,
            Some(&names),
            None,
            &mut resources,
            |_, value, pointer| native_edge_read(value, pointer, true),
        );
        held(read, &mut resources)
    }
}

#[implements("FR-277-AC-14")]
#[implements("FR-244-AC-9")]
#[expect(
    clippy::result_large_err,
    reason = "FR-277-AC-13 forbids allocation after a denied scalar reservation or checked overflow; preserve the inline ZoneCertificateReferenceError, including nested TaskProduct reference denials."
)]
pub(super) fn write_references<O>(
    certificate: &ZoneCertificate<O>,
    identity: Value,
    source: Option<(&TimedSystem<'_, '_>, &EvalContext<'_>)>,
    references: &mut crate::ReferenceScope<'_, '_, '_, '_>,
) -> Result<Value, ZoneCertificateReferenceError> {
    let mut resources = WireResources::new(references, Into::into, Into::into);
    let names = source
        .map(
            #[expect(clippy::result_large_err, reason = "FR-277-AC-13 forbids allocation after a denied scalar reservation or checked overflow; preserve the inline ZoneCertificateReferenceError, including nested TaskProduct reference denials.")]
            |(source, ctx)| source_names(source, ctx, &mut resources),
        )
        .transpose()?;
    let task_product = certificate
        .task_product
        .as_ref()
        .map(|member| {
            resources
                .references
                .as_deref_mut()
                .expect("reference context")
                .resource_member("task_product", |r| {
                    crate::certificate::task_product::task_product_to_wire_with_references(
                        member, r,
                    )
                })
        })
        .transpose()?;
    let written = write_wire(
        certificate,
        identity,
        names.as_ref(),
        task_product,
        &mut resources,
        #[expect(
            clippy::result_large_err,
            reason = "FR-277-AC-13 forbids allocation after a denied scalar reservation or checked overflow; preserve the inline ZoneCertificateReferenceError, including nested TaskProduct reference denials."
        )]
        |resources, edge, pointer| match (&edge.transition, &edge.task_transition) {
            (Some(transition), None) => Ok(resources
                .references
                .as_deref_mut()
                .expect("reference context")
                .resource_suffix(pointer, |r| r.encode_source_transition(transition))?),
            (None, Some(template)) => Ok(resources
                .references
                .as_deref_mut()
                .expect("reference context")
                .resource_suffix(pointer, |r| r.encode_task_template(template))?),
            (None, None) if source.is_some() && edge.part.is_none() => Ok(Value::Null),
            _ => Err(ZoneCertificateWireError::Unsupported("edges").into()),
        },
    );
    held(written, &mut resources)
}

#[implements("FR-230-AC-78")]
#[implements("FR-244-AC-9", "FSpec-FR-418-AC-23")]
fn write_wire<O, E: From<ZoneCertificateWireError>>(
    certificate: &ZoneCertificate<O>,
    identity: Value,
    source: Option<&Names<'_, '_, '_, '_>>,
    task_product: Option<Value>,
    resources: &mut WireResources<'_, '_, '_, '_, '_, E>,
    mut transition_wire: impl FnMut(
        &mut WireResources<'_, '_, '_, '_, '_, E>,
        &CertEdge,
        &str,
    ) -> Result<Value, E>,
) -> Result<Value, E> {
    use ZoneCertificateWireError::Unsupported;
    let bound_capacity = resources.size_mul(
        certificate.nodes.len(),
        source.map_or(0, Names::fixed_len),
        "/bounds",
    )?;
    let mut bounds = resources.vec(bound_capacity, "/bounds")?;
    let nested = banks::source_model(source, certificate.task_product.as_ref());
    if nested.is_some()
        || !certificate.lu_bounds.lower.is_empty()
        || !certificate.lu_bounds.upper.is_empty()
    {
        let names = source.ok_or(Unsupported("bounds"))?;
        if names.len() != certificate.lu_bounds.lower.len()
            || names.len() != certificate.lu_bounds.upper.len()
            || nested.is_some_and(|timed| !super::uniform_banks(timed, &certificate.lu_bounds))
        {
            return Err(Unsupported("bounds").into());
        }
        let mut seen: Vec<&[u8]> = resources.vec(certificate.nodes.len(), "/bounds")?;
        for (node_index, node) in certificate.nodes.iter().enumerate() {
            let mut duplicate = false;
            for key in &seen {
                resources.poll("/bounds")?;
                if *key == node.state_key.as_bytes() {
                    duplicate = true;
                    break;
                }
            }
            if duplicate {
                continue;
            }
            seen.push(node.state_key.as_bytes());
            let layout = names.resolve(node_index, node, resources)?;
            layout.reserve_rows(&mut bounds, resources)?;
            for index in 0..names.len() {
                let Some(name) = layout.name(index) else {
                    continue;
                };
                let at = resources.child("/bounds", bounds.len())?;
                let mut map = Map::new();
                let at_state = resources.child(&at, "state")?;
                let state = resources.state_value(&node.state_key, &at_state)?;
                resources.put(&mut map, "state", state, &at_state)?;
                resources.put_text(&mut map, "clock", name, &at)?;
                for (name, value) in [
                    ("lower", &certificate.lu_bounds.lower[index]),
                    ("upper", &certificate.lu_bounds.upper[index]),
                ] {
                    let pointer = resources.child(&at, name)?;
                    let value = resources
                        .bound_value(value.as_ref().map(|value| (value, false)), &pointer)?;
                    resources.put(&mut map, name, value, &pointer)?;
                }
                bounds.push(Value::Object(map));
            }
        }
    }
    if certificate.components.is_some() {
        return Err(Unsupported("components").into());
    }
    if certificate.non_zeno.is_some() {
        return Err(Unsupported("non_zeno").into());
    }
    if certificate.divergence.is_some() {
        return Err(Unsupported("divergence").into());
    }
    if certificate.state_graph.is_some() {
        return Err(Unsupported("state_graph").into());
    }
    if certificate.refinement.is_some() {
        return Err(Unsupported("refinement").into());
    }
    let mut nodes = resources.vec(certificate.nodes.len(), "/nodes")?;
    for (index, node) in certificate.nodes.iter().enumerate() {
        let at = resources.child("/nodes", index)?;
        resources.poll(&at)?;
        if node.automaton_state != 0 || node.product.is_some() {
            return Err(Unsupported("nodes").into());
        }
        let mut map = Map::new();
        resources.put_count(&mut map, "automaton", 0, &at)?;
        if node.locked {
            resources.put(&mut map, "locked", Value::Bool(true), &at)?;
        }
        let state_at = resources.child(&at, "state")?;
        let state = resources.state_value(&node.state_key, &state_at)?;
        resources.put(&mut map, "state", state, &state_at)?;
        let zone_at = resources.child(&at, "zone")?;
        let zone = resources.zone_value(&node.zone, &zone_at)?;
        resources.put(&mut map, "zone", zone, &zone_at)?;
        nodes.push(Value::Object(map));
    }
    let mut edges = resources.vec(certificate.edges.len(), "/edges")?;
    for (index, edge) in certificate.edges.iter().enumerate() {
        let at = resources.child("/edges", index)?;
        resources.poll(&at)?;
        if edge.silent.is_some()
            || (source.is_none() && (edge.part.is_some() || edge.horizon.is_some()))
        {
            return Err(Unsupported("edges").into());
        }
        let transition_at = resources.child(&at, "transition")?;
        let mut transition = transition_wire(resources, edge, &transition_at)?;
        if let Some(names) = source {
            arguments::write(names.source(), &mut transition, &transition_at, resources)?;
        }
        let mut map = Map::new();
        resources.put(&mut map, "node", Value::from(edge.from), &at)?;
        resources.put(&mut map, "target", Value::from(edge.to), &at)?;
        resources.put(&mut map, "transition", transition, &transition_at)?;
        if let Some(part) = edge.part {
            resources.put(&mut map, "part", Value::from(part), &at)?;
        }
        if let Some(horizon) = &edge.horizon {
            let pointer = resources.child(&at, "horizon")?;
            let mut rows = resources.vec(horizon.len(), &pointer)?;
            for (index, constraint) in horizon.iter().enumerate() {
                let at = resources.child(&pointer, index)?;
                let mut map = Map::new();
                resources.put(&mut map, "place", Value::from(constraint.place()), &at)?;
                resources.put_text(&mut map, "operator", op_text(constraint.op()), &at)?;
                resources.put_rational(&mut map, "bound", constraint.bound(), &at)?;
                rows.push(Value::Object(map));
            }
            resources.put(&mut map, "horizon", Value::Array(rows), &pointer)?;
        }
        edges.push(Value::Object(map));
    }
    let mut map = Map::new();
    if let Some(witness) = &certificate.admitted {
        let cycle = match &witness.target {
            DivergentTarget::Quiescent(_) => &[][..],
            DivergentTarget::Cycle(cycle) => cycle.as_slice(),
            DivergentTarget::Terminal(_) => return Err(Unsupported("admitted").into()),
        };
        let count = witness
            .path
            .len()
            .checked_add(cycle.len())
            .ok_or(ZoneCertificateWireError::Unsupported("admitted"))?;
        let mut path = resources.vec(count, "/admitted/edges")?;
        for edge in witness.path.iter().chain(cycle) {
            resources.poll("/admitted/edges")?;
            path.push(Value::from(*edge));
        }
        let mut admitted = Map::new();
        resources.put(
            &mut admitted,
            "edges",
            Value::Array(path),
            "/admitted/edges",
        )?;
        resources.put(
            &mut admitted,
            "start",
            Value::from(witness.start),
            "/admitted/start",
        )?;
        resources.put(&mut map, "admitted", Value::Object(admitted), "/admitted")?;
    }
    let mut initials = resources.vec(certificate.initials.len(), "/initials")?;
    for initial in &certificate.initials {
        resources.poll("/initials")?;
        initials.push(Value::from(*initial));
    }
    resources.put(&mut map, "bounds", Value::Array(bounds), "/bounds")?;
    resources.put(&mut map, "edges", Value::Array(edges), "/edges")?;
    resources.put(&mut map, "identity", identity, "/identity")?;
    resources.put(&mut map, "initials", Value::Array(initials), "/initials")?;
    resources.put(&mut map, "nodes", Value::Array(nodes), "/nodes")?;
    resources.put_integer(&mut map, "scale", &certificate.scale, "")?;
    if let Some(member) = &certificate.task_product {
        let mut wire = match task_product {
            Some(wire) => wire,
            None => match crate::certificate::task_product::task_product_to_wire(member) {
                Ok(written) => written.map_err(ZoneCertificateWireError::Transition)?,
                Err(stop) => return Err(banks::stopped(resources, "/task_product", stop)),
            },
        };
        if let Some(names) = source {
            arguments::write_subtractions(names.source(), &mut wire, resources)?;
        }
        resources.put(&mut map, "task_product", wire, "/task_product")?;
    }
    Ok(Value::Object(map))
}

#[implements("FR-230-AC-78")]
#[implements("FR-244-AC-9", "FSpec-FR-418-AC-23")]
fn read_wire<O, E: From<ZoneCertificateWireError> + From<TaskProductShapeRefusal>>(
    value: &Value,
    obligation: O,
    source: Option<&Names<'_, '_, '_, '_>>,
    mut task_product: Option<TaskProductCertificate>,
    resources: &mut WireResources<'_, '_, '_, '_, '_, E>,
    mut transition_read: impl FnMut(
        &mut WireResources<'_, '_, '_, '_, '_, E>,
        &Value,
        &str,
    ) -> Result<
        (
            Option<filament_semantic_value::model_transition::ModelTransition>,
            Option<TaskTransitionTemplate>,
        ),
        E,
    >,
) -> Result<(ZoneCertificate<O>, Value), E> {
    let map = resources.object(
        value,
        "",
        &["identity", "scale", "bounds", "nodes", "edges", "initials"],
        &["admitted", "task_product"],
    )?;
    let scale = resources.integer(member(map, "scale"), "/scale")?;
    let bounds = resources.array(member(map, "bounds"), "/bounds")?;
    let node_rows = resources.array(member(map, "nodes"), "/nodes")?;
    let mut nodes = resources.vec(node_rows.len(), "/nodes")?;
    for (index, node) in node_rows.iter().enumerate() {
        let at = resources.child("/nodes", index)?;
        let node = resources.object(node, &at, &["state", "automaton", "zone"], &["locked"])?;
        let automaton_at = resources.child(&at, "automaton")?;
        if resources.count(member(node, "automaton"), &automaton_at)? != 0 {
            return Err(ZoneCertificateWireError::Unsupported("nodes").into());
        }
        let locked_at = resources.child(&at, "locked")?;
        resources.poll(&locked_at)?;
        let locked = match node.get("locked") {
            None => false,
            Some(Value::Bool(true)) => true,
            Some(_) => {
                return refuse(&locked_at, TaskProductShapeReason::NotCanonical).map_err(Into::into)
            }
        };
        let state_at = resources.child(&at, "state")?;
        let zone_at = resources.child(&at, "zone")?;
        nodes.push(CertNode {
            state_key: resources.state(member(node, "state"), &state_at)?,
            automaton_state: 0,
            zone: resources.zone(member(node, "zone"), &zone_at)?,
            locked,
            product: None,
        });
    }
    let mut lu_bounds = LuBounds {
        lower: Vec::new(),
        upper: Vec::new(),
    };
    if matches!(source, Some(Names::Nested(..))) && task_product.is_none() {
        task_product = match map.get("task_product") {
            None => None,
            Some(member) => {
                match crate::certificate::task_product::task_product_from_wire(member) {
                    Ok(read) => Some(read?),
                    Err(stop) => return Err(banks::stopped(resources, "/task_product", stop)),
                }
            }
        };
    }
    let nested = banks::source_model(source, task_product.as_ref());
    if nested.is_some() || !bounds.is_empty() {
        let names = source.ok_or(ZoneCertificateWireError::Unsupported("bounds"))?;
        lu_bounds.lower = resources.vec(names.len(), "/bounds")?;
        lu_bounds.upper = resources.vec(names.len(), "/bounds")?;
        let mut seen: Vec<&[u8]> = resources.vec(nodes.len(), "/bounds")?;
        let mut cursor = 0;
        let mut assigned = banks::prepare(nested, &mut lu_bounds, resources)?;
        for (node_index, node) in nodes.iter().enumerate() {
            let mut duplicate = false;
            for key in &seen {
                resources.poll("/bounds")?;
                if *key == node.state_key.as_bytes() {
                    duplicate = true;
                    break;
                }
            }
            if duplicate {
                continue;
            }
            seen.push(node.state_key.as_bytes());
            let layout = names.resolve(node_index, node, resources)?;
            for index in 0..names.len() {
                let Some(name) = layout.name(index) else {
                    continue;
                };
                let clock = nested
                    .and_then(|timed| timed.bank_start(index))
                    .unwrap_or(index);
                let at = resources.child("/bounds", cursor)?;
                let Some(value) = bounds.get(cursor) else {
                    return refuse(&at, TaskProductShapeReason::NotCanonical).map_err(Into::into);
                };
                let row =
                    resources.object(value, &at, &["state", "clock", "lower", "upper"], &[])?;
                let state_at = resources.child(&at, "state")?;
                let state = resources.state(member(row, "state"), &state_at)?;
                resources.poll(&state_at)?;
                if state != node.state_key {
                    return refuse(&at, TaskProductShapeReason::NotCanonical).map_err(Into::into);
                }
                let clock_at = resources.child(&at, "clock")?;
                resources.poll(&clock_at)?;
                if member(row, "clock").as_str() != Some(name) {
                    return refuse(&at, TaskProductShapeReason::NotCanonical).map_err(Into::into);
                }
                let lower_at = resources.child(&at, "lower")?;
                let upper_at = resources.child(&at, "upper")?;
                let lower = read_lu(member(row, "lower"), &lower_at, resources)?;
                let upper = read_lu(member(row, "upper"), &upper_at, resources)?;
                if lu_bounds.lower.len() < names.len() {
                    lu_bounds.lower.push(lower);
                    lu_bounds.upper.push(upper);
                } else if nested.is_some() && !assigned[clock] {
                    assigned[clock] = true;
                    lu_bounds.lower[clock] = lower;
                    lu_bounds.upper[clock] = upper;
                } else if !resources.integer_equal(
                    lu_bounds.lower[clock].as_ref(),
                    lower.as_ref(),
                    &lower_at,
                )? || !resources.integer_equal(
                    lu_bounds.upper[clock].as_ref(),
                    upper.as_ref(),
                    &upper_at,
                )? {
                    return refuse(&at, TaskProductShapeReason::NotCanonical).map_err(Into::into);
                }
                cursor += 1;
            }
        }
        if cursor != bounds.len() {
            return refuse("/bounds", TaskProductShapeReason::NotCanonical).map_err(Into::into);
        }
        if let (Some(timed), Some(Names::Nested(_, ctx))) = (nested, source) {
            banks::expand(timed, ctx, &scale, &assigned, &mut lu_bounds, resources)?;
        }
    }
    let edge_rows = resources.array(member(map, "edges"), "/edges")?;
    let mut edges = resources.vec(edge_rows.len(), "/edges")?;
    for (index, edge) in edge_rows.iter().enumerate() {
        let at = resources.child("/edges", index)?;
        let optional = if source.is_some() {
            &["part", "horizon"][..]
        } else {
            &[][..]
        };
        let edge = resources.object(edge, &at, &["node", "transition", "target"], optional)?;
        let at_transition = resources.child(&at, "transition")?;
        let (mut source_step, mut task) =
            transition_read(resources, member(edge, "transition"), &at_transition)?;
        if let Some(names) = source {
            arguments::read(
                names.source(),
                member(edge, "transition"),
                source_step.as_mut(),
                task.as_mut(),
                &at_transition,
                resources,
            )?;
        }
        let part_at = resources.child(&at, "part")?;
        if source_step.is_none() && task.is_none() && edge.contains_key("part") {
            return refuse(&part_at, TaskProductShapeReason::NotCanonical).map_err(Into::into);
        }
        let from_at = resources.child(&at, "node")?;
        let from =
            usize::try_from(resources.count(member(edge, "node"), &from_at)?).unwrap_or(usize::MAX);
        let part = edge
            .get("part")
            .map(|value| {
                resources
                    .count(value, &part_at)
                    .map(|number| usize::try_from(number).unwrap_or(usize::MAX))
            })
            .transpose()?;
        let horizon = match edge.get("horizon") {
            None => None,
            Some(value) => {
                let pointer = resources.child(&at, "horizon")?;
                let rows = resources.array(value, &pointer)?;
                let mut horizon = resources.vec(rows.len(), &pointer)?;
                for (index, row) in rows.iter().enumerate() {
                    let at = resources.child(&pointer, index)?;
                    horizon.push(read_constraint(row, &at, resources)?);
                }
                Some(horizon)
            }
        };
        let to_at = resources.child(&at, "target")?;
        let to =
            usize::try_from(resources.count(member(edge, "target"), &to_at)?).unwrap_or(usize::MAX);
        edges.push(CertEdge {
            from,
            transition: source_step,
            task_transition: task,
            part,
            horizon,
            to,
            silent: None,
        });
    }
    let rows = resources.array(member(map, "initials"), "/initials")?;
    let mut initials = resources.vec(rows.len(), "/initials")?;
    for (index, node) in rows.iter().enumerate() {
        let at = resources.child("/initials", index)?;
        initials.push(usize::try_from(resources.count(node, &at)?).unwrap_or(usize::MAX));
    }
    let admitted = match map.get("admitted") {
        None => None,
        Some(witness) => Some(read_witness(witness, &edges, resources)?),
    };
    let mut task_product = match map.get("task_product") {
        None => None,
        Some(member) => Some(match task_product {
            Some(member) => member,
            None => match crate::certificate::task_product::task_product_from_wire(member) {
                Ok(read) => read?,
                Err(stop) => return Err(banks::stopped(resources, "/task_product", stop)),
            },
        }),
    };
    if let (Some(names), Some(product)) = (source, task_product.as_mut()) {
        arguments::read_subtractions(
            names.source(),
            member(map, "task_product"),
            product,
            resources,
        )?;
    }
    let identity = resources.json(member(map, "identity"), "/identity")?;
    Ok((
        ZoneCertificate {
            obligation,
            scale,
            lu_bounds,
            nodes,
            edges,
            initials,
            components: None,
            non_zeno: None,
            divergence: None,
            admitted,
            state_graph: None,
            refinement: None,
            task_product,
        },
        identity,
    ))
}

#[implements("FSpec-FR-418-AC-11")]
fn read_witness<E: From<TaskProductShapeRefusal>>(
    value: &Value,
    edges: &[CertEdge],
    resources: &mut WireResources<'_, '_, '_, '_, '_, E>,
) -> Result<DivergenceWitness, E> {
    let map = resources.object(value, "/admitted", &["start", "edges"], &[])?;
    let start = usize::try_from(resources.count(member(map, "start"), "/admitted/start")?)
        .map_err(|_| TaskProductShapeRefusal {
            pointer: "/admitted/start".to_owned(),
            reason: TaskProductShapeReason::NotCanonical,
        })?;
    let rows = resources.array(member(map, "edges"), "/admitted/edges")?;
    let mut path = resources.vec(rows.len(), "/admitted/edges")?;
    for (index, edge) in rows.iter().enumerate() {
        let at = resources.child("/admitted/edges", index)?;
        path.push(usize::try_from(resources.count(edge, &at)?).map_err(|_| {
            TaskProductShapeRefusal {
                pointer: at,
                reason: TaskProductShapeReason::NotCanonical,
            }
        })?);
    }
    let Some(&last) = path.last() else {
        return Ok(DivergenceWitness {
            start,
            path,
            target: DivergentTarget::Quiescent(start),
        });
    };
    for edge in &path {
        resources.poll("/admitted/edges")?;
        if *edge >= edges.len() {
            return Err(TaskProductShapeRefusal {
                pointer: "/admitted/edges".to_owned(),
                reason: TaskProductShapeReason::Inconsistent,
            }
            .into());
        }
    }
    let end = edges
        .get(last)
        .map(|edge| edge.to)
        .ok_or_else(|| TaskProductShapeRefusal {
            pointer: "/admitted/edges".to_owned(),
            reason: TaskProductShapeReason::Inconsistent,
        })?;
    for k in (0..path.len()).rev() {
        resources.poll("/admitted/edges")?;
        if edges[path[k]].from == end {
            let cycle = resources.copy_slice(&path[k..], "/admitted/edges")?;
            let prefix = resources.copy_slice(&path[..k], "/admitted/edges")?;
            return Ok(DivergenceWitness {
                start,
                target: DivergentTarget::Cycle(cycle),
                path: prefix,
            });
        }
    }
    Ok(DivergenceWitness {
        start,
        path,
        target: DivergentTarget::Quiescent(end),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FSpec-FR-418-AC-11")]
    fn admitted_witness_refuses_an_edge_index_outside_the_certificate() {
        let value = serde_json::json!({"start": 0, "edges": [1]});
        let mut resources = WireResources::legacy(Into::into);
        let refusal = read_witness::<ZoneCertificateWireError>(&value, &[], &mut resources)
            .expect_err("an input path cannot refer outside its certificate");
        assert!(matches!(
            refusal,
            ZoneCertificateWireError::Shape(TaskProductShapeRefusal {
                reason: TaskProductShapeReason::Inconsistent,
                ..
            })
        ));
    }
}
