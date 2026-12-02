// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned projection of source identity facts into timed action fields.

use crate::probability_certificate::ModelKeyScope;
use crate::{FreeDelayActionRow, FreeDelayRow, ProductAction, Schedule};
use filament_exact::{Cancel, ObjectReference};
use filament_semantic_value::identity_limits::IdentityLimits;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::simulation::model::{ModelKeyBudget, ModelKeyError, ModelSystem, ScheduledIdentity};
use ix_trace_rs::implements;
use quire_canonical::{Encode, Node, NodeRef, Sink, Writer};
use std::cmp::Ordering;

/// Derive a schedule from the source owner's admitted identity facts. The
/// caller's admission covers both source encoding and checker projection.
#[implements("FR-204-AC-9", "FR-204-AC-11", "FR-196-AC-25")]
pub(super) fn schedule(
    system: &ModelSystem<'_>,
    identity: &ScheduledIdentity,
    limits: IdentityLimits,
    budget: &mut dyn ModelKeyBudget,
    cancel: &Cancel,
) -> Result<Schedule, ModelKeyError> {
    let source = system.pending_key_bytes_with_budget(identity, &[], limits, budget, cancel)?;
    let scope = ModelKeyScope::new(limits, budget, cancel);
    let receiver = scope.encode(&Receiver(&identity.receiver))?;
    project(
        &scope,
        &identity.operation,
        &receiver,
        identity.arguments.len(),
        &source,
    )
}

/// Project a complete scheduled transition, including opaque clock selectors.
/// The original source owns the pending fact; the checker separately selects
/// its operation, receiver and full nonrandom argument fields.
#[implements("FR-196-AC-25", "FR-921-AC-37", "FR-921-AC-29")]
pub(super) fn schedule_transition(
    system: &ModelSystem<'_>,
    transition: &ModelTransition,
    limits: IdentityLimits,
    budget: &mut dyn ModelKeyBudget,
    cancel: &Cancel,
) -> Result<Schedule, ModelKeyError> {
    let source =
        system.pending_transition_key_bytes_with_budget(transition, &[], limits, budget, cancel)?;
    let scope = ModelKeyScope::new(limits, budget, cancel);
    let receiver = transition
        .receiver()
        .ok_or(ModelKeyError::Unsupported("source scheduled receiver"))?;
    project(
        &scope,
        transition.operation(),
        receiver.as_bytes(),
        transition.arguments().len(),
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
    receiver_bytes: &[u8],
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
    let receiver = scope.read(receiver_bytes)?;
    if !matches!(receiver.root().node(), Node::Object(_)) {
        return Err(ModelKeyError::Unsupported("source scheduled receiver"));
    }
    if !scope
        .compare(receiver_bytes, &scope.encode(&encoded_receiver)?)?
        .is_eq()
    {
        return Err(ModelKeyError::Unsupported("source scheduled receiver"));
    }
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
    ) -> Result<(), quire_canonical::Error> {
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
    ) -> Result<(), quire_canonical::Error> {
        fsl_eval::simulation::model::encode_reference(self.0, writer)
    }
}

/// Build and order action rows from the checker's independently derived races.
#[implements("FR-204-AC-9", "FR-204-AC-11", "FR-921-AC-29")]
pub(super) fn free_delays(
    system: &ModelSystem<'_>,
    rows: &[FreeDelayRow],
    limits: IdentityLimits,
    budget: &mut dyn ModelKeyBudget,
    cancel: &Cancel,
) -> Result<ProductAction, ModelKeyError> {
    let mut body = {
        let scope = ModelKeyScope::new(limits, budget, cancel);
        scope.work(rows.len().max(1))?;
        scope.vector(rows.len())?
    };
    for row in rows {
        let given = pairs(system, &row.given, limits, budget, cancel)?;
        let free = pairs(system, &row.free, limits, budget, cancel)?;
        body.push(FreeDelayActionRow { given, free });
    }
    let scope = ModelKeyScope::new(limits, budget, cancel);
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
    budget: &mut dyn ModelKeyBudget,
    cancel: &Cancel,
) -> Result<Vec<(Schedule, T)>, ModelKeyError> {
    let mut projected = {
        let scope = ModelKeyScope::new(limits, budget, cancel);
        scope.work(entries.len().max(1))?;
        scope.vector(entries.len())?
    };
    for (identity, delay) in entries {
        let schedule = schedule(system, identity, limits, budget, cancel)?;
        projected.push((schedule, *delay));
    }
    let scope = ModelKeyScope::new(limits, budget, cancel);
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
    use crate::{ProbabilityDocumentError, ProbabilityDocumentLimit, ProbabilityKeyAdmission};
    use filament_exact::{CancelCause, Meter, ObjectId, ScalarLimits};
    use ix_trace_rs::trace;

    fn funded<T>(
        storage_bound: u64,
        identity: IdentityLimits,
        accounting: ScalarLimits,
        cancel: &Cancel,
        operation: impl FnOnce(&ModelKeyScope<'_>) -> Result<T, ModelKeyError>,
    ) -> Result<T, ProbabilityDocumentError> {
        let mut meter = Meter::new(accounting).with_cancel(cancel.clone());
        let mut storage = 0;
        let mut admission =
            ProbabilityKeyAdmission::new(&mut meter, &mut storage, storage_bound, cancel);
        let result = {
            let scope = ModelKeyScope::new(identity, &mut admission, cancel);
            operation(&scope)
        };
        result.map_err(|error| admission.refusal(error))
    }

    fn receiver() -> ObjectReference {
        ObjectReference::new(
            crate::fixture_universe(1),
            crate::fixture_effective(2),
            ObjectId::new("receiver").expect("a concrete receiver"),
        )
    }

    #[test]
    #[trace("FR-196-AC-25")]
    fn source_fields_keep_typed_arguments_and_distinct_opaque_clock_selectors() {
        let cancel = Cancel::new();
        funded(u64::MAX, IdentityLimits::default(), crate::AccountingLimits::default().0, &cancel, |scope| {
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
                let schedule = project(scope, operation, &receiver_bytes, 2, source.as_bytes())?;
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
        let operation = r#"{"node":"Call/choose","package":"fixture"}"#;
        // Denial and cancellation precede reading these deliberately invalid
        // source facts, so neither may be collapsed into a shape refusal.
        let source = b"unread source facts";
        let cancel = Cancel::new();
        assert!(matches!(
            funded(
                0,
                IdentityLimits::default(),
                crate::AccountingLimits::default().0,
                &cancel,
                |scope| { project(scope, operation, b"{}", 0, source) }
            ),
            Err(ProbabilityDocumentError::Limit {
                limit: ProbabilityDocumentLimit::StorageBytes,
                ..
            })
        ));
        let mut no_work = crate::AccountingLimits::default().0;
        no_work.work_units = 0;
        assert!(matches!(
            funded(
                u64::MAX,
                IdentityLimits::default(),
                no_work,
                &cancel,
                |scope| project(scope, operation, b"{}", 0, source)
            ),
            Err(ProbabilityDocumentError::Accounting(_))
        ));
        assert!(matches!(
            funded(
                u64::MAX,
                IdentityLimits {
                    input_bytes: 1,
                    ..IdentityLimits::default()
                },
                crate::AccountingLimits::default().0,
                &cancel,
                |scope| project(scope, operation, b"{}", 0, source),
            ),
            Err(ProbabilityDocumentError::KeyEncoding(_))
        ));
        cancel.cancel(CancelCause::Deadline);
        assert!(matches!(
            funded(
                u64::MAX,
                IdentityLimits::default(),
                crate::AccountingLimits::default().0,
                &cancel,
                |scope| { project(scope, operation, b"{}", 0, source) }
            ),
            Err(ProbabilityDocumentError::Cancelled(CancelCause::Deadline))
        ));
    }

    fn selector_world() -> crate::timed_world::World {
        use serde_json::json;
        let mut package: serde_json::Value = serde_json::from_slice(&crate::timed_world::document(
            &["x", "y"],
            &[("choose", &["x", "y"])],
        ))
        .unwrap();
        package["types"][1]["operations"][0]["params"] = json!([{
            "identity":crate::timed_world::ident("Call/choose/c"),"name":"c",
            "typeRef":"ix://filament/native/Clock","presence":"required","nullable":false,
            "defaultKind":"none","multiplicity":{"lower":1,"upper":1,"ordered":false,"unique":true},
            "origin":{"source":{"sourceIdentity":crate::timed_world::ident("spec"),"path":"spec.fspec","startLine":1,"startColumn":1}},
        }]);
        crate::timed_world::world(
            &serde_json::to_vec(&package).unwrap(),
            crate::timed_hand_models::PROFILES,
            &format!(
                "{}\
            pre Choose using v on M::Call::choose {{ c >= 1 ms }}\n\
            post Chosen using v on M::Call::choose {{ self.x = 0 ms and self.y = 0 ms }}\n\
            time invariant Bound when {{ true }} {{ self.x <= 2 ms }}\n\
            probabilistic Mean using inf on M over (c: M::Call) under every scheduler on origin \
            {{ expected elapsed until holds(c.late) >= 1 ms }}\n",
                crate::timed_world::DENSE
            ),
        )
    }

    fn projected(
        system: &ModelSystem<'_>,
        scheduled: &ModelTransition,
        storage_bound: u64,
        accounting: ScalarLimits,
        cancel: &Cancel,
    ) -> Result<Schedule, ProbabilityDocumentError> {
        let mut meter = Meter::new(accounting).with_cancel(cancel.clone());
        let mut storage = 0;
        let mut admission =
            ProbabilityKeyAdmission::new(&mut meter, &mut storage, storage_bound, cancel);
        schedule_transition(
            system,
            scheduled,
            IdentityLimits::default(),
            &mut admission,
            cancel,
        )
        .map_err(|error| admission.refusal(error))
    }

    #[trace("FR-196-AC-25", "FR-921-AC-37")]
    #[test]
    fn complete_transition_projection_preserves_both_actual_selector_tails() {
        let world = selector_world();
        let system = world.system();
        let claim = world
            .package
            .graph()
            .probabilistic_model()
            .claims()
            .iter()
            .find(|claim| claim.name == "Mean")
            .unwrap();
        let timed =
            fsl_eval::simulation::model::TimedSystem::for_subject(&system, &claim.subject).unwrap();
        let initial = timed.initial().pop().unwrap();
        let steps = timed.guarded_steps(initial.discrete()).unwrap();
        let cancel = Cancel::new();
        let mut schedules = std::collections::BTreeSet::new();
        for step in steps {
            let scheduled = system.scheduled_transition(step.transition()).unwrap();
            let schedule = projected(
                &system,
                &scheduled,
                u64::MAX,
                crate::AccountingLimits::default().0,
                &cancel,
            )
            .unwrap();
            let expected = format!(
                "[{},{},[{}]]",
                scheduled.operation(),
                scheduled.receiver().unwrap(),
                scheduled.arguments().join(",")
            );
            assert_eq!(schedule.as_bytes(), expected.as_bytes());
            assert_eq!(
                scheduled.arguments().len(),
                1,
                "the actual clock selector remains scheduled"
            );
            schedules.insert(schedule.as_bytes().to_vec());
        }
        assert_eq!(
            schedules.len(),
            2,
            "x and y are distinct complete source identities"
        );
    }

    #[trace("FR-921-AC-29", "FR-921-AC-37")]
    #[test]
    fn complete_transition_projection_retains_actual_denials() {
        let world = selector_world();
        let system = world.system();
        let claim = world
            .package
            .graph()
            .probabilistic_model()
            .claims()
            .iter()
            .find(|claim| claim.name == "Mean")
            .unwrap();
        let timed =
            fsl_eval::simulation::model::TimedSystem::for_subject(&system, &claim.subject).unwrap();
        let initial = timed.initial().pop().unwrap();
        let steps = timed.guarded_steps(initial.discrete()).unwrap();
        let scheduled = system.scheduled_transition(steps[0].transition()).unwrap();
        let cancel = Cancel::new();
        assert!(matches!(
            projected(
                &system,
                &scheduled,
                0,
                crate::AccountingLimits::default().0,
                &cancel
            ),
            Err(ProbabilityDocumentError::Limit {
                limit: ProbabilityDocumentLimit::StorageBytes,
                bound: 0,
                ..
            })
        ));
        let mut no_work = crate::AccountingLimits::default().0;
        no_work.work_units = 0;
        assert!(matches!(
            projected(&system, &scheduled, u64::MAX, no_work, &cancel),
            Err(ProbabilityDocumentError::Accounting(_))
        ));
        cancel.cancel(CancelCause::Requested);
        assert!(matches!(
            projected(
                &system,
                &scheduled,
                u64::MAX,
                crate::AccountingLimits::default().0,
                &cancel
            ),
            Err(ProbabilityDocumentError::Cancelled(CancelCause::Requested))
        ));
    }
}
