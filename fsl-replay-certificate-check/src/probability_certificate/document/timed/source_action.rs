// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned projection of source identity facts into timed action fields.

use crate::probability_certificate::ModelKeyScope;
use crate::{FreeDelayActionRow, FreeDelayRow, ProductAction, Schedule};
use filament_canonical::{Encode, Node, NodeRef, Sink, Writer};
use filament_exact::{Cancel, ObjectReference};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{ModelKeyError, ModelSystem, ScheduledIdentity};
use fsl_replay_base::product_action::ScheduleExt as _;
use ix_trace_rs::implements;
use std::cmp::Ordering;

/// Derive a schedule from the source owner's admitted identity facts. The
/// caller's admission covers both source encoding and checker projection.
#[implements("FR-204-AC-9", "FR-204-AC-11", "FR-196-AC-25")]
pub(super) fn schedule(
    system: &ModelSystem<'_>,
    identity: &ScheduledIdentity,
    limits: IdentityLimits,
    ctx: &EvalContext<'_>,
) -> Result<Schedule, ModelKeyError> {
    let source = system.pending_key_bytes_with_budget(identity, &[], limits, ctx)?;
    let scope = ModelKeyScope::new(limits, ctx.bounds(), ctx.builder());
    project(
        &scope,
        &identity.operation,
        &identity.receiver,
        identity.arguments.len(),
        &source,
    )
}

/// Project the three distinct source fields, preserving the receiver and
/// argument documents verbatim. In particular, a clock selector is not a
/// value to decode and re-encode through the data-value algebra.
#[implements("FR-204-AC-9", "FR-204-AC-11", "FR-196-AC-25")]
fn project(
    scope: &ModelKeyScope<'_>,
    operation: &str,
    receiver: &ObjectReference,
    argument_count: usize,
    source: &[u8],
) -> Result<Schedule, ModelKeyError> {
    let declaration = scope.read(operation.as_bytes())?;
    let Node::Object(fields) = declaration.root().node() else {
        return Err(ModelKeyError::Unsupported("source operation declaration"));
    };
    if fields.len() != 2
        || !matches!(
            declaration.root().get("package").map(|node| node.node()),
            Some(Node::String(_))
        )
        || !matches!(
            declaration.root().get("node").map(|node| node.node()),
            Some(Node::String(_))
        )
    {
        return Err(ModelKeyError::Unsupported("source operation declaration"));
    }
    let facts = scope.read(source)?;
    let Node::Array(mut pending) = facts.root().node() else {
        return Err(ModelKeyError::Unsupported("source drawn identity"));
    };
    if pending.len() != 3
        || !matches!(
            pending.next().map(|node| node.node()),
            Some(Node::String("drawn"))
        )
    {
        return Err(ModelKeyError::Unsupported("source drawn identity"));
    }
    let identity = pending
        .next()
        .ok_or(ModelKeyError::Unsupported("source scheduled identity"))?;
    if !matches!(pending.next().map(|node| node.node()), Some(Node::Array(random)) if random.len() == 0)
    {
        return Err(ModelKeyError::Unsupported("undrawn source identity"));
    }
    let Node::Array(mut fields) = identity.node() else {
        return Err(ModelKeyError::Unsupported("source scheduled identity"));
    };
    if fields.len() != 3 {
        return Err(ModelKeyError::Unsupported("source scheduled identity"));
    }
    let encoded_operation = fields
        .next()
        .ok_or(ModelKeyError::Unsupported("source operation"))?;
    let encoded_receiver = fields
        .next()
        .ok_or(ModelKeyError::Unsupported("source receiver"))?;
    let encoded_arguments = fields
        .next()
        .ok_or(ModelKeyError::Unsupported("source arguments"))?;
    scope.work(3)?;
    if !scope
        .compare(&scope.encode(&encoded_operation)?, operation.as_bytes())?
        .is_eq()
        || !matches!(encoded_receiver.node(), Node::Object(_))
    {
        return Err(ModelKeyError::Unsupported("source scheduled fields"));
    }
    let receiver_bytes = scope.encode(&Receiver(receiver))?;
    if !scope
        .compare(&receiver_bytes, &scope.encode(&encoded_receiver)?)?
        .is_eq()
    {
        return Err(ModelKeyError::Unsupported("source scheduled receiver"));
    }
    let receiver = scope.read(&receiver_bytes)?;
    let Node::Array(encoded_arguments) = encoded_arguments.node() else {
        return Err(ModelKeyError::Unsupported("source scheduled arguments"));
    };
    if encoded_arguments.len() != argument_count {
        return Err(ModelKeyError::Unsupported(
            "source scheduled argument count",
        ));
    }
    let mut arguments = scope.vector(argument_count)?;
    for argument in encoded_arguments {
        scope.work(1)?;
        arguments.push(argument);
    }
    let bytes = scope.encode(&Fields {
        operation: declaration.root(),
        receiver: receiver.root(),
        arguments: &arguments,
    })?;
    let projected = scope.read(&bytes)?;
    // This codec only retains the already-derived fields under the same scope.
    Schedule::from_node_with_scope(projected.root(), scope)
}

struct Fields<'a> {
    operation: NodeRef<'a>,
    receiver: NodeRef<'a>,
    arguments: &'a [NodeRef<'a>],
}

impl Encode for Fields<'_> {
    #[implements("FR-196-AC-25")]
    fn encode_into<S: Sink + ?Sized>(
        &self,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        writer.begin_array()?;
        self.operation.encode_into(writer)?;
        self.receiver.encode_into(writer)?;
        writer.begin_array()?;
        for argument in self.arguments {
            argument.encode_into(writer)?;
        }
        writer.end_array()?;
        writer.end_array()
    }
}

struct Receiver<'a>(&'a ObjectReference);

impl Encode for Receiver<'_> {
    #[implements("FR-196-AC-25")]
    fn encode_into<S: Sink + ?Sized>(
        &self,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        fsl_eval::simulation::model::encode_reference(self.0, writer)
    }
}

/// Build and order action rows from the checker's independently derived races.
#[implements("FR-204-AC-9", "FR-204-AC-11", "FR-921-AC-29")]
pub(super) fn free_delays<R: std::borrow::Borrow<FreeDelayRow>>(
    system: &ModelSystem<'_>,
    rows: &[R],
    limits: IdentityLimits,
    ctx: &EvalContext<'_>,
) -> Result<ProductAction, ModelKeyError> {
    let mut body = {
        let scope = ModelKeyScope::new(limits, ctx.bounds(), ctx.builder());
        scope.work(rows.len().max(1))?;
        scope.vector(rows.len())?
    };
    for row in rows {
        let row = row.borrow();
        let given = pairs(system, &row.given, limits, ctx)?;
        let free = pairs(system, &row.free, limits, ctx)?;
        body.push(FreeDelayActionRow { given, free });
    }
    let scope = ModelKeyScope::new(limits, ctx.bounds(), ctx.builder());
    for at in 1..body.len() {
        let mut cursor = at;
        while cursor > 0 && compare_rows(&scope, &body[cursor - 1], &body[cursor])?.is_gt() {
            scope.work(1)?;
            body.swap(cursor - 1, cursor);
            cursor -= 1;
        }
    }
    Ok(ProductAction::FreeDelays(body))
}

#[implements("FR-204-AC-9", "FR-204-AC-11", "FR-196-AC-25")]
fn pairs<T: Copy>(
    system: &ModelSystem<'_>,
    entries: &[(ScheduledIdentity, T)],
    limits: IdentityLimits,
    ctx: &EvalContext<'_>,
) -> Result<Vec<(Schedule, T)>, ModelKeyError> {
    let mut projected = {
        let scope = ModelKeyScope::new(limits, ctx.bounds(), ctx.builder());
        scope.work(entries.len().max(1))?;
        scope.vector(entries.len())?
    };
    for (identity, delay) in entries {
        let schedule = schedule(system, identity, limits, ctx)?;
        projected.push((schedule, *delay));
    }
    let scope = ModelKeyScope::new(limits, ctx.bounds(), ctx.builder());
    for at in 1..projected.len() {
        let mut cursor = at;
        while cursor > 0
            && scope
                .compare(
                    projected[cursor - 1].0.as_bytes(),
                    projected[cursor].0.as_bytes(),
                )?
                .is_gt()
        {
            scope.work(1)?;
            projected.swap(cursor - 1, cursor);
            cursor -= 1;
        }
    }
    Ok(projected)
}

#[implements("FR-204-AC-9")]
fn compare_rows(
    scope: &ModelKeyScope<'_>,
    left: &FreeDelayActionRow,
    right: &FreeDelayActionRow,
) -> Result<Ordering, ModelKeyError> {
    for ((_, left), (_, right)) in left.given.iter().zip(&right.given) {
        scope.work(1)?;
        let order = left.cmp(right);
        if !order.is_eq() {
            return Ok(order);
        }
    }
    scope.work(1)?;
    Ok(left.given.len().cmp(&right.given.len()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::probability_certificate::{ProbabilityBounds, ProbabilityCheck};
    use crate::{ProbabilityDocumentError, ProbabilityKeyAdmission};
    use filament_exact::{CancelCause, ObjectId};
    use ix_trace_rs::trace;

    fn funded<T>(
        storage_bound: u64,
        identity: IdentityLimits,
        visits: u64,
        cancel: &Cancel,
        operation: impl FnOnce(&ModelKeyScope<'_>) -> Result<T, ModelKeyError>,
    ) -> Result<T, ProbabilityDocumentError> {
        let limits = crate::ProbabilityDocumentLimits {
            bytes: u64::MAX,
            storage_bytes: storage_bound,
            states: 1024,
            edges: 1024,
            scalar_bits: 1 << 20,
            state_edge_visits: visits,
        };
        let bounds = ProbabilityBounds::new(&limits, cancel);
        let meter = ProbabilityCheck::start(&bounds);
        let mut storage = 0;
        let mut admission =
            ProbabilityKeyAdmission::new(&meter, &mut storage, storage_bound, cancel);
        let result = {
            let scope = ModelKeyScope::new(
                identity,
                admission.meter().bounds(),
                admission.meter().storage(),
            );
            operation(&scope)
        };
        result.map_err(|error| admission.refusal(error))
    }

    fn receiver() -> ObjectReference {
        fsl_replay_base::test_support::fixture_object_reference(
            crate::fixture_universe(1),
            crate::fixture_effective(2),
            "receiver",
        )
    }

    #[test]
    #[trace("FR-196-AC-25")]
    fn source_fields_keep_typed_arguments_and_distinct_opaque_clock_selectors() {
        let cancel = Cancel::new();
        funded(u64::MAX, IdentityLimits::default(), u64::MAX, &cancel, |scope| {
            let receiver = receiver();
            let receiver_bytes = scope.encode(&Receiver(&receiver))?;
            let receiver_text = std::str::from_utf8(&receiver_bytes).expect("canonical UTF-8");
            let operation = r#"{"node":"Call/choose","package":"fixture"}"#;
            let mut projected = Vec::new();
            for field in ["x", "y"] {
                // These are source key documents, not interpreted data values.
                let arguments = format!(r#"{{"type":"integer","value":"7"}},{{"field":{{"node":"Call/{field}","package":"fixture"}},"object":{receiver_text},"path":[],"type":"clock_place"}}"#);
                let expected = format!("[{operation},{receiver_text},[{arguments}]]");
                let source = format!(r#"["drawn",{expected},[]]"#);
                let schedule = project(scope, operation, &receiver, 2, source.as_bytes())?;
                assert_eq!(schedule.as_bytes(), expected.as_bytes());
                projected.push(schedule);
            }
            assert_ne!(projected[0], projected[1], "selector identity survives projection");
            Ok(())
        }).expect("the caller admits exact source field projection");
    }

    #[test]
    #[trace("FR-921-AC-29")]
    fn source_field_projection_retains_actual_storage_work_byte_and_cancel_stops() {
        let receiver = receiver();
        let operation = r#"{"node":"Call/choose","package":"fixture"}"#;
        // Denial and cancellation precede reading these deliberately invalid
        // source facts, so neither may be collapsed into a shape refusal.
        let source = b"unread source facts";
        let cancel = Cancel::new();
        assert!(matches!(
            funded(0, IdentityLimits::default(), u64::MAX, &cancel, |scope| {
                project(scope, operation, &receiver, 0, source)
            }),
            Err(ProbabilityDocumentError::Stopped(record))
                if record.cause == fsl_foundation::stop_record::StopCause::StorageLimit
                    && record.setting == Some("exact_prob.storage_bytes")
                    && record.bound == Some(0)
        ));
        // Projection takes no stage visit: an exhausted visit count does not
        // stop it, and the invalid source facts are refused for their shape.
        let no_work = 0;
        assert!(matches!(
            funded(
                u64::MAX,
                IdentityLimits::default(),
                no_work,
                &cancel,
                |scope| project(scope, operation, &receiver, 0, source)
            ),
            Err(ProbabilityDocumentError::Unsupported)
        ));
        assert!(matches!(
            funded(
                u64::MAX,
                IdentityLimits { input_bytes: 1 },
                u64::MAX,
                &cancel,
                |scope| project(scope, operation, &receiver, 0, source),
            ),
            Err(ProbabilityDocumentError::KeyEncoding(_))
        ));
        cancel.cancel(CancelCause::Deadline);
        assert!(matches!(
            funded(
                u64::MAX,
                IdentityLimits::default(),
                u64::MAX,
                &cancel,
                |scope| { project(scope, operation, &receiver, 0, source) }
            ),
            Err(ProbabilityDocumentError::Stopped(record))
            if record.cause == fsl_foundation::stop_record::StopCause::Deadline
        ));
    }
}
