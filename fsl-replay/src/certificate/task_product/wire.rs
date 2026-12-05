// SPDX-License-Identifier: AGPL-3.0-or-later
//! The JSON codec of FSpec FR-418's `task_product` member and of
//! `TaskTransitionTemplate` (the `TaskProductCertificate` and
//! `TaskTransitionTemplate` definitions of the FR-331 schema, FR-418-AC-11).
//!
//! The reader is strict: it admits exactly the schema's shape and refuses
//! everything else with a [`TaskProductShapeRefusal`], which maps onto the
//! certificate's `malformed` rule at the `task_product` member. It checks
//! wire shape only; recomputing the product is the checker's work.

use filament_canonical::Limits;
use filament_exact::{Integer, Rational};
use filament_semantic_value::model_transition::ModelTransition;
use ix_trace_rs::implements;
use serde_json::{json, Map, Value};

use super::{
    TaskArrivalKind, TaskClockCeiling, TaskClosureEvidence, TaskClosureMethod,
    TaskDiagonalConstraint, TaskDiagonalOperator, TaskProductCertificate, TaskQueueBound,
    TaskSubtraction, TaskTimeProgress, TaskTransitionTemplate,
};
use crate::certificate::closure::CertificateRejection;
use crate::certificate::{CertificateLocus, CertificateRule};
use crate::shared_wire::{RationalObject, TransitionIdentity, WireDefect, WireDefectKind};
use crate::TaskTransitionAction;

mod resources;
pub(crate) use resources::WireResources;

/// The largest index or count the wire carries (RFC 8785 exact integers).
const MAX_COUNT: u64 = 9_007_199_254_740_991;

/// The byte bound of one transition-identity text.
const IDENTITY_LIMITS: Limits = Limits::new(1 << 20);

/// Why a `task_product` value is not a `TaskProductCertificate`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TaskProductShapeReason {
    /// A required member is absent.
    Missing,
    /// A member the definition does not name.
    UnknownMember,
    /// The value is of another JSON kind.
    WrongKind,
    /// An integer outside its range, or a string that is not the canonical
    /// spelling of its type, or a rational not in lowest terms.
    NotCanonical,
    /// An enumerated spelling the definition does not list.
    UnknownVariant,
    /// Members that are individually valid but contradict each other, such
    /// as a closure label that does not belong to the method, a cap the
    /// method forbids, or an empty `queue_bounds`.
    Inconsistent,
}

/// A `task_product` value that is not a `TaskProductCertificate`, with the
/// JSON pointer (relative to the member) of the first offence.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
#[error("task_product{pointer}: {reason:?}")]
pub struct TaskProductShapeRefusal {
    /// The JSON pointer of the offence, empty for the member itself.
    pub pointer: String,
    /// What is wrong there.
    pub reason: TaskProductShapeReason,
}

impl TaskProductShapeRefusal {
    /// The certificate rejection FSpec FR-418 gives it: `malformed` at the
    /// certificate member `{member: task_product}`.
    pub fn rejection(&self) -> CertificateRejection {
        CertificateRejection {
            rule: CertificateRule::Malformed,
            at: CertificateLocus::CertificateMember(
                filament_contract_model::CertificateMember::TaskProduct,
            ),
        }
    }
}

/// A value that has no wire spelling.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
#[error("the task-product value has no wire spelling")]
pub struct TaskProductWireError;

/// A task-product carrier failure retaining its reference/resource cause.
#[derive(Debug, thiserror::Error)]
pub enum TaskProductReferenceError {
    /// Closed certificate metadata was refused.
    #[error(transparent)]
    Shape(#[from] TaskProductShapeRefusal),
    /// The native certificate has no wire spelling.
    #[error(transparent)]
    Wire(#[from] TaskProductWireError),
    /// Canonical conversion stopped under the original caller's resources.
    #[error(transparent)]
    Reference(#[from] crate::ReferenceCodecError),
}

pub(crate) fn refuse<T>(
    pointer: &str,
    reason: TaskProductShapeReason,
) -> Result<T, TaskProductShapeRefusal> {
    Err(TaskProductShapeRefusal {
        pointer: pointer.to_owned(),
        reason,
    })
}

pub(crate) fn child(pointer: &str, name: impl std::fmt::Display) -> String {
    format!("{pointer}/{name}")
}

/// An object whose members are exactly `required` plus any of `optional`.
pub(crate) fn object<'v>(
    value: &'v Value,
    pointer: &str,
    required: &[&str],
    optional: &[&str],
) -> Result<&'v Map<String, Value>, TaskProductShapeRefusal> {
    let Some(map) = value.as_object() else {
        return refuse(pointer, TaskProductShapeReason::WrongKind);
    };
    for name in map.keys() {
        if !required.contains(&name.as_str()) && !optional.contains(&name.as_str()) {
            return refuse(&child(pointer, name), TaskProductShapeReason::UnknownMember);
        }
    }
    for name in required {
        if !map.contains_key(*name) {
            return refuse(&child(pointer, name), TaskProductShapeReason::Missing);
        }
    }
    Ok(map)
}

pub(crate) fn member<'v>(map: &'v Map<String, Value>, name: &str) -> &'v Value {
    // Callers read only members `object` has proved present.
    map.get(name).unwrap_or(&Value::Null)
}

pub(crate) fn array<'v>(
    value: &'v Value,
    pointer: &str,
) -> Result<&'v [Value], TaskProductShapeRefusal> {
    value
        .as_array()
        .map(Vec::as_slice)
        .ok_or(TaskProductShapeRefusal {
            pointer: pointer.to_owned(),
            reason: TaskProductShapeReason::WrongKind,
        })
}

fn text(value: &Value, pointer: &str) -> Result<String, TaskProductShapeRefusal> {
    match value.as_str() {
        Some("") => refuse(pointer, TaskProductShapeReason::NotCanonical),
        Some(text) => Ok(text.to_owned()),
        None => refuse(pointer, TaskProductShapeReason::WrongKind),
    }
}

pub(crate) fn count(value: &Value, pointer: &str) -> Result<u64, TaskProductShapeRefusal> {
    match value.as_u64() {
        Some(count) if count <= MAX_COUNT => Ok(count),
        Some(_) => refuse(pointer, TaskProductShapeReason::NotCanonical),
        None => refuse(
            pointer,
            if value.is_number() {
                TaskProductShapeReason::NotCanonical
            } else {
                TaskProductShapeReason::WrongKind
            },
        ),
    }
}

pub(crate) fn integer(value: &Value, pointer: &str) -> Result<Integer, TaskProductShapeRefusal> {
    let Some(spelling) = value.as_str() else {
        return refuse(pointer, TaskProductShapeReason::WrongKind);
    };
    spelling
        .parse()
        .or_else(|_| refuse(pointer, TaskProductShapeReason::NotCanonical))
}

fn positive_integer(value: &Value, pointer: &str) -> Result<Integer, TaskProductShapeRefusal> {
    let value = integer(value, pointer)?;
    if value.is_zero() || value.is_negative() {
        return refuse(pointer, TaskProductShapeReason::NotCanonical);
    }
    Ok(value)
}

/// Checks `value` against the schema's `TypedValue` definition (FSpec
/// FR-181): a closed object per `type`.
#[ix_trace_rs::string_edge]
#[implements("FR-356-AC-5")]
fn typed_value(value: &Value, pointer: &str) -> Result<(), TaskProductShapeRefusal> {
    let mut stack: Vec<Pending<'_>> = Vec::new();
    stack.extend(typed_shallow(value, pointer)?);
    while let Some(top) = stack.last_mut() {
        match top.next_child()? {
            Some((inner, at)) => stack.extend(typed_shallow(inner, &at)?),
            None => {
                stack.pop();
            }
        }
    }
    Ok(())
}

/// The nested `TypedValue`s of a value, still to check in order.
enum Pending<'v> {
    One(Option<(&'v Value, String)>),
    Elements {
        items: std::iter::Enumerate<std::slice::Iter<'v, Value>>,
        base: String,
    },
    Fields {
        items: std::iter::Enumerate<std::slice::Iter<'v, Value>>,
        base: String,
    },
}

impl<'v> Pending<'v> {
    /// The next nested value and its pointer, after the checks its row needs.
    fn next_child(&mut self) -> Result<Option<(&'v Value, String)>, TaskProductShapeRefusal> {
        match self {
            Self::One(inner) => Ok(inner.take()),
            Self::Elements { items, base } => Ok(items
                .next()
                .map(|(index, element)| (element, child(base, index)))),
            Self::Fields { items, base } => {
                for (index, field) in items.by_ref() {
                    let at = child(base, index);
                    let row = object(field, &at, &["name", "value"], &[])?;
                    text(member(row, "name"), &child(&at, "name"))?;
                    match member(row, "value") {
                        Value::Null => {}
                        inner => return Ok(Some((inner, child(&at, "value")))),
                    }
                }
                Ok(None)
            }
        }
    }
}

/// Checks `value` itself against the schema's `TypedValue` definition (FSpec
/// FR-181), and returns the nested values it holds, to check in order.
fn typed_shallow<'v>(
    value: &'v Value,
    pointer: &str,
) -> Result<Option<Pending<'v>>, TaskProductShapeRefusal> {
    let Some(kind) = value.get("type").and_then(Value::as_str) else {
        return refuse(pointer, TaskProductShapeReason::WrongKind);
    };
    let at = |name: &str| child(pointer, name);
    let hex = |name: &str, width: usize, even: bool| -> Result<(), TaskProductShapeRefusal> {
        let spelling = member_str(value, name).unwrap_or("");
        let digits = spelling
            .bytes()
            .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte));
        let sized = if even {
            spelling.len().is_multiple_of(2)
        } else {
            spelling.len() == width
        };
        if digits && sized {
            Ok(())
        } else {
            refuse(&at(name), TaskProductShapeReason::NotCanonical)
        }
    };
    let list = |map: &'v Map<String, Value>,
                name: &str|
     -> Result<Option<Pending<'v>>, TaskProductShapeRefusal> {
        let base = at(name);
        let items = array(member(map, name), &base)?;
        Ok(Some(Pending::Elements {
            items: items.iter().enumerate(),
            base,
        }))
    };
    let checked: Result<(), TaskProductShapeRefusal> = match kind {
        "null" => object(value, pointer, &["type"], &[]).map(drop),
        "integer" => {
            let map = object(value, pointer, &["type", "value"], &[])?;
            integer(member(map, "value"), &at("value")).map(drop)
        }
        "boolean" => {
            let map = object(value, pointer, &["type", "value"], &[])?;
            match member(map, "value") {
                Value::Bool(_) => Ok(()),
                _ => refuse(&at("value"), TaskProductShapeReason::WrongKind),
            }
        }
        "float32" => {
            object(value, pointer, &["type", "bits"], &[])?;
            match member_str(value, "bits") {
                Some(_) => hex("bits", 8, false),
                None => refuse(&at("bits"), TaskProductShapeReason::WrongKind),
            }
        }
        "float64" => {
            object(value, pointer, &["type", "bits"], &[])?;
            match member_str(value, "bits") {
                Some(_) => hex("bits", 16, false),
                None => refuse(&at("bits"), TaskProductShapeReason::WrongKind),
            }
        }
        "rational" => {
            let map = object(
                value,
                pointer,
                &["type", "numerator", "denominator"],
                &["unit"],
            )?;
            integer(member(map, "numerator"), &at("numerator"))?;
            positive_integer(member(map, "denominator"), &at("denominator"))?;
            map.get("unit")
                .map_or(Ok(()), |unit| text(unit, &at("unit")).map(drop))
        }
        "decimal" => {
            let map = object(value, pointer, &["type", "coefficient", "scale"], &["unit"])?;
            integer(member(map, "coefficient"), &at("coefficient"))?;
            integer(member(map, "scale"), &at("scale"))?;
            map.get("unit")
                .map_or(Ok(()), |unit| text(unit, &at("unit")).map(drop))
        }
        "text" => {
            let map = object(value, pointer, &["type", "value"], &[])?;
            match member(map, "value") {
                Value::String(_) => Ok(()),
                _ => refuse(&at("value"), TaskProductShapeReason::WrongKind),
            }
        }
        "option" => {
            let map = object(value, pointer, &["type", "value"], &[])?;
            match member(map, "value") {
                Value::Null => Ok(()),
                inner => return Ok(Some(Pending::One(Some((inner, at("value")))))),
            }
        }
        "set" | "bag" | "sequence" | "ordered-set" => {
            let map = object(value, pointer, &["type", "elements"], &[])?;
            return list(map, "elements");
        }
        "record" => {
            let map = object(value, pointer, &["type", "name", "fields"], &[])?;
            text(member(map, "name"), &at("name"))?;
            let base = at("fields");
            let items = array(member(map, "fields"), &base)?;
            return Ok(Some(Pending::Fields {
                items: items.iter().enumerate(),
                base,
            }));
        }
        "tuple" => {
            let map = object(value, pointer, &["type", "name", "components"], &[])?;
            text(member(map, "name"), &at("name"))?;
            return list(map, "components");
        }
        "enum" => {
            let map = object(value, pointer, &["type", "name", "member"], &[])?;
            text(member(map, "name"), &at("name"))?;
            text(member(map, "member"), &at("member")).map(drop)
        }
        "union" => {
            let map = object(
                value,
                pointer,
                &["type", "name", "member", "components"],
                &[],
            )?;
            text(member(map, "name"), &at("name"))?;
            text(member(map, "member"), &at("member"))?;
            return list(map, "components");
        }
        "reference" => {
            let map = object(
                value,
                pointer,
                &["type", "universe", "object_type", "identity"],
                &[],
            )?;
            node_id(member(map, "universe"), &at("universe"))?;
            effective_id(member(map, "object_type"), &at("object_type"))?;
            text(member(map, "identity"), &at("identity")).map(drop)
        }
        _ => refuse(&at("type"), TaskProductShapeReason::UnknownVariant),
    };
    checked.map(|()| None)
}

fn member_str<'v>(value: &'v Value, name: &str) -> Option<&'v str> {
    value.get(name).and_then(Value::as_str)
}

fn effective_id(value: &Value, pointer: &str) -> Result<(), TaskProductShapeRefusal> {
    if crate::spine::is_effective_form(value) {
        Ok(())
    } else {
        refuse(pointer, TaskProductShapeReason::WrongKind)
    }
}

fn node_id(value: &Value, pointer: &str) -> Result<(), TaskProductShapeRefusal> {
    let map = object(value, pointer, &["ordinal", "package", "path"], &[])?;
    count(member(map, "ordinal"), &child(pointer, "ordinal"))?;
    text(member(map, "package"), &child(pointer, "package"))?;
    array(member(map, "path"), &child(pointer, "path")).map(drop)
}

/// Whether two source transitions have one wire spelling. The FR-331 wire
/// carries an operation as one string, the declaration identity text or a name
/// (FR-120), so a transition read from a certificate equals the checker's own
/// transition exactly when their wire spellings agree. Equal identities agree
/// without being written.
#[implements("FR-120-AC-40")]
pub fn same_source_transition(left: &ModelTransition, right: &ModelTransition) -> bool {
    if left == right {
        return true;
    }
    match (
        crate::task_source_transition_wire(left),
        crate::task_source_transition_wire(right),
    ) {
        (Ok(left), Ok(right)) => left == right,
        _ => false,
    }
}

pub(crate) fn rational(value: &Value, pointer: &str) -> Result<Rational, TaskProductShapeRefusal> {
    object(value, pointer, &RationalObject::MEMBERS, &[])?;
    RationalObject::read(value).map_err(|defect| shared_defect(pointer, defect))
}

fn enumerated<T: Copy>(
    value: &Value,
    pointer: &str,
    table: &[(&str, T)],
) -> Result<T, TaskProductShapeRefusal> {
    let Some(spelling) = value.as_str() else {
        return refuse(pointer, TaskProductShapeReason::WrongKind);
    };
    table
        .iter()
        .find(|(name, _)| *name == spelling)
        .map(|(_, variant)| *variant)
        .ok_or(TaskProductShapeRefusal {
            pointer: pointer.to_owned(),
            reason: TaskProductShapeReason::UnknownVariant,
        })
}

pub(crate) const ACTIONS: [(&str, TaskTransitionAction); 8] = [
    ("activate", TaskTransitionAction::Activate),
    ("release", TaskTransitionAction::Release),
    ("dispatch", TaskTransitionAction::Dispatch),
    ("preempt", TaskTransitionAction::Preempt),
    ("resume", TaskTransitionAction::Resume),
    ("complete", TaskTransitionAction::Complete),
    ("budget-change", TaskTransitionAction::BudgetChange),
    ("deadline-miss", TaskTransitionAction::DeadlineMiss),
];

pub(crate) fn action_name(action: TaskTransitionAction) -> &'static str {
    ACTIONS
        .iter()
        .find(|(_, candidate)| *candidate == action)
        .map_or("", |(name, _)| name)
}

/// A shared wire value's refusal at `pointer`, in this codec's reasons.
pub(crate) fn shared_defect(pointer: &str, defect: WireDefect) -> TaskProductShapeRefusal {
    let reason = match defect.kind {
        WireDefectKind::Missing => TaskProductShapeReason::Missing,
        WireDefectKind::UnknownMember => TaskProductShapeReason::UnknownMember,
        WireDefectKind::WrongKind => TaskProductShapeReason::WrongKind,
        WireDefectKind::Invalid => TaskProductShapeReason::NotCanonical,
        WireDefectKind::UnknownVariant => TaskProductShapeReason::UnknownVariant,
    };
    TaskProductShapeRefusal {
        pointer: format!("{pointer}{}", defect.pointer),
        reason,
    }
}

/// A source transition identity, its receiver and arguments checked against
/// FSpec's `TypedValue`.
pub(crate) fn source_transition(
    value: &Value,
    pointer: &str,
) -> Result<ModelTransition, TaskProductShapeRefusal> {
    let identity = TransitionIdentity::read_within(value, IDENTITY_LIMITS)
        .map_err(|defect| shared_defect(pointer, defect))?;
    if let Some(receiver) = value.get("receiver").filter(|receiver| !receiver.is_null()) {
        typed_value(receiver, &child(pointer, "receiver"))?;
    }
    let arguments_at = child(pointer, "arguments");
    for (index, argument) in value
        .get("arguments")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
        .enumerate()
    {
        typed_value(argument, &child(&arguments_at, index))?;
    }
    Ok(identity.into_model())
}

pub(crate) fn source_transition_wire(
    transition: &ModelTransition,
) -> Result<Value, TaskProductWireError> {
    crate::task_source_transition_wire(transition).map_err(|_| TaskProductWireError)
}

impl TaskTransitionTemplate {
    /// Write both source arms with the original package-bound reference codec.
    ///
    /// # Errors
    /// Preserves typed reference, resource and cancellation failures.
    #[implements("FR-277-AC-14")]
    pub fn to_wire_with_references(
        &self,
        references: &mut crate::ReferenceScope<'_, '_, '_, '_>,
    ) -> Result<Value, crate::ReferenceCodecError> {
        references.encode_task_template(self)
    }

    /// Restore both source arms before constructing this native template.
    ///
    /// # Errors
    /// Preserves malformed-wire, reference, resource and cancellation failures.
    pub fn from_wire_with_references(
        value: &Value,
        references: &mut crate::ReferenceScope<'_, '_, '_, '_>,
    ) -> Result<Self, crate::ReferenceCodecError> {
        references.restore_task_template(value)
    }

    /// Reads a `TaskTransitionTemplate` (FR-418-AC-11): the closed shape
    /// with `type` `task-transition-template`, and no occurrence,
    /// generation, demand, jitter or deadline.
    ///
    /// # Errors
    ///
    /// [`TaskProductShapeRefusal`] naming the first offence.
    pub fn from_wire(value: &Value) -> Result<Self, TaskProductShapeRefusal> {
        Self::read(value, "")
    }

    pub(crate) fn read(value: &Value, pointer: &str) -> Result<Self, TaskProductShapeRefusal> {
        let map = object(
            value,
            pointer,
            &[
                "type",
                "action",
                "taskset",
                "task",
                "job_rank",
                "slot",
                "release",
                "source_transition",
            ],
            &["priority"],
        )?;
        if member(map, "type").as_str() != Some("task-transition-template") {
            return refuse(
                &child(pointer, "type"),
                TaskProductShapeReason::UnknownVariant,
            );
        }
        let source = match member(map, "source_transition") {
            Value::Null => None,
            value => Some(source_transition(
                value,
                &child(pointer, "source_transition"),
            )?),
        };
        let priority = map
            .get("priority")
            .map(|value| count(value, &child(pointer, "priority")))
            .transpose()?;
        Ok(Self {
            action: enumerated(member(map, "action"), &child(pointer, "action"), &ACTIONS)?,
            task_set: text(member(map, "taskset"), &child(pointer, "taskset"))?,
            task: text(member(map, "task"), &child(pointer, "task"))?,
            job_rank: count(member(map, "job_rank"), &child(pointer, "job_rank"))?,
            slot: count(member(map, "slot"), &child(pointer, "slot"))?,
            release: source_transition(member(map, "release"), &child(pointer, "release"))?,
            source_transition: source,
            priority,
        })
    }

    /// The template's wire value, members in ascending order.
    ///
    /// # Errors
    ///
    /// [`TaskProductWireError`] when a source transition has no spelling.
    pub fn to_wire(&self) -> Result<Value, TaskProductWireError> {
        let mut map = Map::new();
        map.insert("action".to_owned(), json!(action_name(self.action)));
        map.insert("job_rank".to_owned(), json!(self.job_rank));
        if let Some(priority) = self.priority {
            map.insert("priority".to_owned(), json!(priority));
        }
        map.insert("release".to_owned(), source_transition_wire(&self.release)?);
        map.insert("slot".to_owned(), json!(self.slot));
        map.insert(
            "source_transition".to_owned(),
            match &self.source_transition {
                Some(transition) => source_transition_wire(transition)?,
                None => Value::Null,
            },
        );
        map.insert("task".to_owned(), json!(self.task));
        map.insert("taskset".to_owned(), json!(self.task_set));
        map.insert("type".to_owned(), json!("task-transition-template"));
        Ok(Value::Object(map))
    }

    /// Whether `other` names the same finite template, comparing source
    /// transitions by their wire spelling ([`same_source_transition`]).
    pub fn same_identity(&self, other: &Self) -> bool {
        self.action == other.action
            && self.task_set == other.task_set
            && self.task == other.task
            && self.job_rank == other.job_rank
            && self.slot == other.slot
            && self.priority == other.priority
            && same_source_transition(&self.release, &other.release)
            && match (&self.source_transition, &other.source_transition) {
                (None, None) => true,
                (Some(left), Some(right)) => same_source_transition(left, right),
                _ => false,
            }
    }
}

const METHODS: [(&str, TaskClosureMethod); 2] = [
    (
        "closed-finite-product/v1",
        TaskClosureMethod::ClosedFiniteProduct,
    ),
    (
        "closed-no-release-product/v1",
        TaskClosureMethod::ClosedNoReleaseProduct,
    ),
];

const CLOSURES: [(&str, TaskClosureEvidence); 2] = [
    (
        "recompute-all-reachable-successors/v1",
        TaskClosureEvidence::RecomputeAllReachableSuccessors,
    ),
    (
        "recompute-all-source-successors-no-task-release/v1",
        TaskClosureEvidence::RecomputeAllSourceSuccessorsNoTaskRelease,
    ),
];

const ARRIVALS: [(&str, TaskArrivalKind); 2] = [
    ("periodic", TaskArrivalKind::Periodic),
    ("sporadic", TaskArrivalKind::Sporadic),
];

const OPERATORS: [(&str, TaskDiagonalOperator); 4] = [
    ("<", TaskDiagonalOperator::Less),
    ("<=", TaskDiagonalOperator::LessOrEqual),
    (">", TaskDiagonalOperator::Greater),
    (">=", TaskDiagonalOperator::GreaterOrEqual),
];

impl TaskProductCertificate {
    /// Encode references in every subtraction's source-transition template.
    ///
    /// # Errors
    /// Retains typed conversion, resource and cancellation failures.
    #[implements("FR-277-AC-14")]
    pub fn to_wire_with_references(
        &self,
        references: &mut crate::ReferenceScope<'_, '_, '_, '_>,
    ) -> Result<Value, TaskProductReferenceError> {
        references.carrier(|references| {
            self.write_with(
                &mut WireResources::new(references, Into::into, Into::into),
                |resources, template, pointer| {
                    Ok(resources
                        .references
                        .as_deref_mut()
                        .expect("reference context")
                        .resource_suffix(pointer, |r| r.encode_task_template(template))?)
                },
            )
        })
    }

    /// Restore subtraction templates using the original package context.
    ///
    /// # Errors
    /// Retains shape, reference, resource and cancellation failures.
    pub fn from_wire_with_references(
        value: &Value,
        references: &mut crate::ReferenceScope<'_, '_, '_, '_>,
    ) -> Result<Self, TaskProductReferenceError> {
        Self::read_with(
            value,
            &mut WireResources::new(references, Into::into, Into::into),
            |resources, value, pointer| {
                Ok(resources
                    .references
                    .as_deref_mut()
                    .expect("reference context")
                    .resource_suffix(pointer, |references| {
                        references.restore_task_template(value)
                    })?)
            },
        )
    }

    /// Reads a `task_product` member (FR-418-AC-11, AC-14): the
    /// `bounded-subtraction-diagonal/v1` abstraction, the structured
    /// `time_progress`, and the four arrays, each row closed. It refuses an
    /// unknown method, a closure label that is not the method's, a zero cap
    /// under `closed-finite-product/v1`, a nonzero cap, clock ceilings,
    /// diagonals or subtractions under `closed-no-release-product/v1`, an
    /// empty `queue_bounds`, and a template or subtraction that carries an
    /// exact task identity.
    ///
    /// # Errors
    ///
    /// [`TaskProductShapeRefusal`] naming the first offence.
    pub fn from_wire(value: &Value) -> Result<Self, TaskProductShapeRefusal> {
        Self::read_with(
            value,
            &mut WireResources::legacy(Into::into),
            |_, value, pointer| TaskTransitionTemplate::read(value, pointer),
        )
    }

    fn read_with<E: From<TaskProductShapeRefusal>>(
        value: &Value,
        resources: &mut WireResources<'_, '_, '_, '_, '_, E>,
        mut transition: impl FnMut(
            &mut WireResources<'_, '_, '_, '_, '_, E>,
            &Value,
            &str,
        ) -> Result<TaskTransitionTemplate, E>,
    ) -> Result<Self, E> {
        let map = resources.object(
            value,
            "",
            &[
                "abstraction",
                "queue_bounds",
                "clock_ceilings",
                "diagonal_constraints",
                "subtractions",
                "time_progress",
            ],
            &[],
        )?;
        resources.work("/abstraction", Self::ABSTRACTION.len())?;
        if member(map, "abstraction").as_str() != Some(Self::ABSTRACTION) {
            return refuse("/abstraction", TaskProductShapeReason::UnknownVariant)
                .map_err(Into::into);
        }
        let progress = resources.object(
            member(map, "time_progress"),
            "/time_progress",
            &["method", "live_job_cap", "closure"],
            &[],
        )?;
        let method = resources.enumerated(
            member(progress, "method"),
            "/time_progress/method",
            &METHODS,
        )?;
        let live_job_cap = resources.count(
            member(progress, "live_job_cap"),
            "/time_progress/live_job_cap",
        )?;
        let closure = resources.enumerated(
            member(progress, "closure"),
            "/time_progress/closure",
            &CLOSURES,
        )?;
        let (cap_ok, closure_ok) = match method {
            TaskClosureMethod::ClosedFiniteProduct => (
                live_job_cap > 0,
                closure == TaskClosureEvidence::RecomputeAllReachableSuccessors,
            ),
            TaskClosureMethod::ClosedNoReleaseProduct => (
                live_job_cap == 0,
                closure == TaskClosureEvidence::RecomputeAllSourceSuccessorsNoTaskRelease,
            ),
        };
        if !cap_ok {
            return refuse(
                "/time_progress/live_job_cap",
                TaskProductShapeReason::Inconsistent,
            )
            .map_err(Into::into);
        }
        if !closure_ok {
            return refuse(
                "/time_progress/closure",
                TaskProductShapeReason::Inconsistent,
            )
            .map_err(Into::into);
        }

        let rows = resources.array(member(map, "queue_bounds"), "/queue_bounds")?;
        if rows.is_empty() {
            return refuse("/queue_bounds", TaskProductShapeReason::Inconsistent)
                .map_err(Into::into);
        }
        let mut queue_bounds = resources.vec(rows.len(), "/queue_bounds")?;
        for (index, row) in rows.iter().enumerate() {
            let at = resources.child("/queue_bounds", index)?;
            queue_bounds.push(read_queue_bound(row, &at, resources)?);
        }
        let rows = resources.array(member(map, "clock_ceilings"), "/clock_ceilings")?;
        let mut clock_ceilings = resources.vec(rows.len(), "/clock_ceilings")?;
        for (index, row) in rows.iter().enumerate() {
            let at = resources.child("/clock_ceilings", index)?;
            clock_ceilings.push(read_ceiling(row, &at, resources)?);
        }
        let rows = resources.array(member(map, "diagonal_constraints"), "/diagonal_constraints")?;
        let mut diagonal_constraints = resources.vec(rows.len(), "/diagonal_constraints")?;
        for (index, row) in rows.iter().enumerate() {
            let at = resources.child("/diagonal_constraints", index)?;
            diagonal_constraints.push(read_diagonal(row, &at, resources)?);
        }
        let rows = resources.array(member(map, "subtractions"), "/subtractions")?;
        let mut subtractions = resources.vec(rows.len(), "/subtractions")?;
        for (index, row) in rows.iter().enumerate() {
            let at = resources.child("/subtractions", index)?;
            subtractions.push(read_subtraction(row, &at, resources, &mut transition)?);
        }
        if method == TaskClosureMethod::ClosedNoReleaseProduct {
            for (name, empty) in [
                ("clock_ceilings", clock_ceilings.is_empty()),
                ("diagonal_constraints", diagonal_constraints.is_empty()),
                ("subtractions", subtractions.is_empty()),
            ] {
                if !empty {
                    return refuse(&format!("/{name}"), TaskProductShapeReason::Inconsistent)
                        .map_err(Into::into);
                }
            }
        }
        Ok(Self {
            abstraction: Self::ABSTRACTION,
            clock_ceilings,
            diagonal_constraints,
            queue_bounds,
            subtractions,
            time_progress: TaskTimeProgress {
                method,
                live_job_cap,
                closure,
            },
        })
    }

    /// The member's wire value, members in ascending order. It writes what
    /// the value holds; whether the value is a correct product is the
    /// checker's question, not the writer's.
    ///
    /// # Errors
    ///
    /// [`TaskProductWireError`] when a source transition has no spelling.
    pub fn to_wire(&self) -> Result<Value, TaskProductWireError> {
        self.write_with(
            &mut WireResources::legacy(|_| TaskProductWireError),
            |_, template, _| template.to_wire(),
        )
    }

    fn write_with<E>(
        &self,
        resources: &mut WireResources<'_, '_, '_, '_, '_, E>,
        mut transition: impl FnMut(
            &mut WireResources<'_, '_, '_, '_, '_, E>,
            &TaskTransitionTemplate,
            &str,
        ) -> Result<Value, E>,
    ) -> Result<Value, E> {
        let mut queue_bounds = resources.vec(self.queue_bounds.len(), "/queue_bounds")?;
        for (index, row) in self.queue_bounds.iter().enumerate() {
            let at = resources.child("/queue_bounds", index)?;
            resources.work(&at, 1)?;
            let mut map = Map::new();
            resources.put_text(&mut map, "arrival", row.arrival.as_str(), &at)?;
            for (name, value) in [
                ("interarrival", &row.interarrival),
                ("max_jitter", &row.max_jitter),
                ("relative_deadline", &row.relative_deadline),
                ("work_lower", &row.work_lower),
                ("work_upper", &row.work_upper),
            ] {
                resources.put_rational(&mut map, name, value, &at)?;
            }
            resources.put_count(&mut map, "max_jobs", row.max_jobs, &at)?;
            resources.put_text(&mut map, "task", &row.task, &at)?;
            resources.put_text(&mut map, "taskset", &row.task_set, &at)?;
            queue_bounds.push(Value::Object(map));
        }
        let mut clock_ceilings = resources.vec(self.clock_ceilings.len(), "/clock_ceilings")?;
        for (index, row) in self.clock_ceilings.iter().enumerate() {
            let at = resources.child("/clock_ceilings", index)?;
            resources.work(&at, 1)?;
            let mut map = Map::new();
            resources.put_text(&mut map, "clock", &row.clock, &at)?;
            resources.put_integer(&mut map, "maximum", &row.maximum, &at)?;
            clock_ceilings.push(Value::Object(map));
        }
        let mut diagonal_constraints =
            resources.vec(self.diagonal_constraints.len(), "/diagonal_constraints")?;
        for (index, row) in self.diagonal_constraints.iter().enumerate() {
            let at = resources.child("/diagonal_constraints", index)?;
            resources.work(&at, 1)?;
            let mut map = Map::new();
            resources.put_integer(&mut map, "constant", &row.constant, &at)?;
            resources.put_text(&mut map, "left", &row.left, &at)?;
            resources.put_text(&mut map, "operator", row.operator.as_str(), &at)?;
            resources.put_text(&mut map, "right", &row.right, &at)?;
            diagonal_constraints.push(Value::Object(map));
        }
        let mut subtractions = resources.vec(self.subtractions.len(), "/subtractions")?;
        for (index, row) in self.subtractions.iter().enumerate() {
            let at = resources.child("/subtractions", index)?;
            resources.work(&at, 1)?;
            let mut map = Map::new();
            resources.put_text(&mut map, "clock", &row.clock, &at)?;
            resources.put_integer(&mut map, "constant", &row.constant, &at)?;
            let pointer = resources.child(&at, "transition")?;
            let value = transition(resources, &row.transition, &pointer)?;
            resources.put(&mut map, "transition", value, &at)?;
            subtractions.push(Value::Object(map));
        }
        let mut progress = Map::new();
        resources.put_text(
            &mut progress,
            "closure",
            self.time_progress.closure.as_str(),
            "/time_progress",
        )?;
        resources.put_count(
            &mut progress,
            "live_job_cap",
            self.time_progress.live_job_cap,
            "/time_progress",
        )?;
        resources.put_text(
            &mut progress,
            "method",
            self.time_progress.method.as_str(),
            "/time_progress",
        )?;
        let mut map = Map::new();
        resources.put_text(&mut map, "abstraction", self.abstraction, "")?;
        for (name, value) in [
            ("clock_ceilings", Value::Array(clock_ceilings)),
            ("diagonal_constraints", Value::Array(diagonal_constraints)),
            ("queue_bounds", Value::Array(queue_bounds)),
            ("subtractions", Value::Array(subtractions)),
            ("time_progress", Value::Object(progress)),
        ] {
            resources.put(&mut map, name, value, "")?;
        }
        Ok(Value::Object(map))
    }
}

#[implements("FR-277-AC-13")]
fn read_queue_bound<E: From<TaskProductShapeRefusal>>(
    value: &Value,
    pointer: &str,
    resources: &mut WireResources<'_, '_, '_, '_, '_, E>,
) -> Result<TaskQueueBound, E> {
    let map = resources.object(
        value,
        pointer,
        &[
            "taskset",
            "task",
            "arrival",
            "interarrival",
            "relative_deadline",
            "max_jitter",
            "work_lower",
            "work_upper",
            "max_jobs",
        ],
        &[],
    )?;
    let names = [
        "taskset",
        "task",
        "arrival",
        "interarrival",
        "relative_deadline",
        "max_jitter",
        "work_lower",
        "work_upper",
        "max_jobs",
    ];
    let mut paths: [String; 9] = std::array::from_fn(|_| String::new());
    for (path, name) in paths.iter_mut().zip(names) {
        *path = resources.child(pointer, name)?;
    }
    let at = |name: &str| {
        paths[names
            .iter()
            .position(|candidate| *candidate == name)
            .expect("declared field")]
        .as_str()
    };
    Ok(TaskQueueBound {
        task_set: resources.read_text(member(map, "taskset"), at("taskset"))?,
        task: resources.read_text(member(map, "task"), at("task"))?,
        arrival: resources.enumerated(member(map, "arrival"), at("arrival"), &ARRIVALS)?,
        interarrival: resources.rational(member(map, "interarrival"), at("interarrival"))?,
        relative_deadline: resources
            .rational(member(map, "relative_deadline"), at("relative_deadline"))?,
        max_jitter: resources.rational(member(map, "max_jitter"), at("max_jitter"))?,
        work_lower: resources.rational(member(map, "work_lower"), at("work_lower"))?,
        work_upper: resources.rational(member(map, "work_upper"), at("work_upper"))?,
        max_jobs: read_positive_count(member(map, "max_jobs"), at("max_jobs"), resources)?,
    })
}

fn read_ceiling<E: From<TaskProductShapeRefusal>>(
    value: &Value,
    pointer: &str,
    resources: &mut WireResources<'_, '_, '_, '_, '_, E>,
) -> Result<TaskClockCeiling, E> {
    let map = resources.object(value, pointer, &["clock", "maximum"], &[])?;
    let clock = resources.child(pointer, "clock")?;
    let maximum = resources.child(pointer, "maximum")?;
    Ok(TaskClockCeiling {
        clock: resources.read_text(member(map, "clock"), &clock)?,
        maximum: read_positive_integer(member(map, "maximum"), &maximum, resources)?,
    })
}

fn read_diagonal<E: From<TaskProductShapeRefusal>>(
    value: &Value,
    pointer: &str,
    resources: &mut WireResources<'_, '_, '_, '_, '_, E>,
) -> Result<TaskDiagonalConstraint, E> {
    let map = resources.object(
        value,
        pointer,
        &["left", "operator", "right", "constant"],
        &[],
    )?;
    let left = resources.child(pointer, "left")?;
    let operator = resources.child(pointer, "operator")?;
    let right = resources.child(pointer, "right")?;
    let constant = resources.child(pointer, "constant")?;
    Ok(TaskDiagonalConstraint {
        left: resources.read_text(member(map, "left"), &left)?,
        operator: resources.enumerated(member(map, "operator"), &operator, &OPERATORS)?,
        right: resources.read_text(member(map, "right"), &right)?,
        constant: resources.integer(member(map, "constant"), &constant)?,
    })
}

fn read_subtraction<E: From<TaskProductShapeRefusal>>(
    value: &Value,
    pointer: &str,
    resources: &mut WireResources<'_, '_, '_, '_, '_, E>,
    transition: &mut impl FnMut(
        &mut WireResources<'_, '_, '_, '_, '_, E>,
        &Value,
        &str,
    ) -> Result<TaskTransitionTemplate, E>,
) -> Result<TaskSubtraction, E> {
    let map = resources.object(value, pointer, &["transition", "clock", "constant"], &[])?;
    let at_transition = resources.child(pointer, "transition")?;
    let clock = resources.child(pointer, "clock")?;
    let constant = resources.child(pointer, "constant")?;
    Ok(TaskSubtraction {
        transition: transition(resources, member(map, "transition"), &at_transition)?,
        clock: resources.read_text(member(map, "clock"), &clock)?,
        constant: read_positive_integer(member(map, "constant"), &constant, resources)?,
    })
}

fn read_positive_count<E: From<TaskProductShapeRefusal>>(
    value: &Value,
    pointer: &str,
    resources: &mut WireResources<'_, '_, '_, '_, '_, E>,
) -> Result<u64, E> {
    let value = resources.count(value, pointer)?;
    if value == 0 {
        return refuse(pointer, TaskProductShapeReason::NotCanonical).map_err(Into::into);
    }
    Ok(value)
}

fn read_positive_integer<E: From<TaskProductShapeRefusal>>(
    value: &Value,
    pointer: &str,
    resources: &mut WireResources<'_, '_, '_, '_, '_, E>,
) -> Result<Integer, E> {
    let value = resources.integer(value, pointer)?;
    resources.work(pointer, 1)?;
    if value.is_zero() || value.is_negative() {
        return refuse(pointer, TaskProductShapeReason::NotCanonical).map_err(Into::into);
    }
    Ok(value)
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;

    use super::*;

    const VECTORS: &str = "proposals/backend-provider-v1/zone-certificate-vectors.json";

    fn vectors() -> Value {
        let bytes = filament_specification::published_file(VECTORS).expect("FSpec publishes ZC");
        serde_json::from_slice(bytes).expect("the vectors are JSON")
    }

    fn vector(id: &str) -> Value {
        vectors()["vectors"]
            .as_array()
            .expect("vectors")
            .iter()
            .find(|vector| vector["id"] == id)
            .unwrap_or_else(|| panic!("vector {id}"))
            .clone()
    }

    /// A published certificate's `task_product` member.
    fn member_of(id: &str) -> Value {
        vector(id)["document"]["task_product"].clone()
    }

    /// A malformed vector applied to its base document, and the value at its
    /// pointer, which the vector replaces.
    fn malformed(id: &str) -> (Value, String) {
        let all = vectors();
        let row = all["malformed_vectors"]
            .as_array()
            .expect("malformed vectors")
            .iter()
            .find(|row| row["id"] == id)
            .unwrap_or_else(|| panic!("malformed vector {id}"))
            .clone();
        let mut document = vector(row["base"].as_str().expect("base"))["document"].clone();
        let pointer = row["pointer"].as_str().expect("pointer").to_owned();
        *document.pointer_mut(&pointer).expect("pointer") = row["value"].clone();
        (document, pointer)
    }

    fn mutated(base: &Value, edit: impl FnOnce(&mut Value)) -> Value {
        let mut value = base.clone();
        edit(&mut value);
        value
    }

    fn refusal(value: &Value) -> TaskProductShapeRefusal {
        TaskProductCertificate::from_wire(value).expect_err("the shape is refused")
    }

    /// The published members read and write back to the published bytes.
    #[trace("FSpec-TC-371", "FSpec-FR-418-AC-11")]
    #[test]
    fn the_published_members_round_trip_byte_for_byte() {
        for id in ["ZC-19", "ZC-23", "ZC-26", "ZC-30"] {
            let document = vector(id)["document"].clone();
            let canonical = vector(id)["canonical_text"].as_str().map(str::to_owned);
            let read = TaskProductCertificate::from_wire(&document["task_product"])
                .unwrap_or_else(|error| panic!("{id}: {error}"));
            let written = read.to_wire().expect("writes");
            assert_eq!(written, document["task_product"], "{id}");
            if let Some(canonical) = canonical {
                let text = serde_json::to_string(&written).expect("text");
                assert!(canonical.contains(&text), "{id} canonical bytes");
            }
        }
    }

    /// The template is the closed finite shape.
    #[trace("FSpec-TC-371", "FSpec-FR-418-AC-11")]
    #[test]
    fn a_template_round_trips_and_carries_an_optional_priority() {
        let mut value = member_of("ZC-19")["subtractions"][0]["transition"].clone();
        value["priority"] = json!(3);
        let template = TaskTransitionTemplate::from_wire(&value).expect("reads");
        assert_eq!(template.priority, Some(3));
        assert_eq!(template.to_wire().expect("writes"), value);
        let mut other = value.clone();
        other["priority"] = json!(4);
        let other = TaskTransitionTemplate::from_wire(&other).expect("reads");
        assert!(template.same_identity(&template));
        assert!(!template.same_identity(&other));
    }

    /// ZC-20 and ZC-21 as published: an exact identity or an occurrence is
    /// not a template.
    #[trace("FSpec-TC-371", "FSpec-FR-418-AC-11")]
    #[test]
    fn the_published_exact_task_identity_vectors_are_not_templates() {
        for (id, reason) in [
            ("ZC-20", TaskProductShapeReason::UnknownMember),
            ("ZC-21", TaskProductShapeReason::UnknownMember),
        ] {
            let (document, pointer) = malformed(id);
            let refused =
                TaskTransitionTemplate::from_wire(document.pointer(&pointer).expect("transition"))
                    .expect_err("refused");
            assert_eq!(refused.reason, reason, "{id}");
        }
    }

    /// ZC-22, ZC-27 and ZC-29 as published.
    #[trace("FSpec-TC-371", "FSpec-FR-418-AC-11")]
    #[test]
    fn the_published_malformed_members_are_refused_at_task_product() {
        for (id, pointer) in [
            ("ZC-22", "/subtractions/0/transition/deadline"),
            ("ZC-27", "/time_progress/live_job_cap"),
            ("ZC-29", "/queue_bounds"),
        ] {
            let (document, _) = malformed(id);
            let refused = refusal(&document["task_product"]);
            assert_eq!(refused.pointer, pointer, "{id}");
            let rejection = refused.rejection();
            assert_eq!(rejection.rule, CertificateRule::Malformed);
            assert_eq!(
                rejection.at,
                CertificateLocus::CertificateMember(
                    filament_contract_model::CertificateMember::TaskProduct
                )
            );
        }
    }

    /// Occurrence, generation and exact quantities on a template.
    #[trace("FSpec-TC-371", "FSpec-FR-418-AC-11")]
    #[test]
    fn an_occurrence_or_generation_added_to_a_template_is_refused() {
        let base = member_of("ZC-19");
        for name in ["job", "generation", "demand", "jitter", "deadline"] {
            let value = mutated(&base, |value| {
                value["subtractions"][0]["transition"][name] = json!(0);
            });
            assert_eq!(
                refusal(&value).reason,
                TaskProductShapeReason::UnknownMember,
                "{name}"
            );
        }
    }

    /// Unknown method, foreign closure label, and a policy member.
    #[trace("FSpec-TC-371", "FSpec-FR-418-AC-11")]
    #[test]
    fn an_unknown_method_a_foreign_closure_label_or_a_policy_is_refused() {
        let base = member_of("ZC-19");
        let method = mutated(&base, |value| {
            value["time_progress"]["method"] = json!("closed-finite-product/v2");
        });
        assert_eq!(
            refusal(&method).reason,
            TaskProductShapeReason::UnknownVariant
        );
        let label = mutated(&base, |value| {
            value["time_progress"]["closure"] = json!("asserted-closed");
        });
        assert_eq!(
            refusal(&label).reason,
            TaskProductShapeReason::UnknownVariant
        );
        let swapped = mutated(&base, |value| {
            value["time_progress"]["closure"] =
                json!("recompute-all-source-successors-no-task-release/v1");
        });
        assert_eq!(refusal(&swapped).pointer, "/time_progress/closure");
        let zero = mutated(&base, |value| {
            value["time_progress"]["live_job_cap"] = json!(0)
        });
        assert_eq!(refusal(&zero).pointer, "/time_progress/live_job_cap");
        let policy = mutated(&base, |value| value["policy"] = json!("edf"));
        assert_eq!(
            refusal(&policy).reason,
            TaskProductShapeReason::UnknownMember
        );
        let missing = mutated(&base, |value| {
            value
                .as_object_mut()
                .expect("object")
                .remove("subtractions");
        });
        assert_eq!(refusal(&missing).reason, TaskProductShapeReason::Missing);
    }

    /// AC-14 shape: a positive cap, scheduler clocks, diagonals or
    /// subtractions under the no-release method.
    #[trace("FSpec-TC-371", "FSpec-FR-418-AC-14")]
    #[test]
    fn the_no_release_method_refuses_a_cap_and_scheduler_metadata() {
        let base = member_of("ZC-26");
        let cap = mutated(&base, |value| {
            value["time_progress"]["live_job_cap"] = json!(1)
        });
        assert_eq!(refusal(&cap).pointer, "/time_progress/live_job_cap");
        let ceiling = mutated(&base, |value| {
            value["clock_ceilings"] = json!([{"clock": "A.service", "maximum": "2"}]);
        });
        assert_eq!(refusal(&ceiling).pointer, "/clock_ceilings");
        let diagonal = mutated(&base, |value| {
            value["diagonal_constraints"] =
                json!([{"left": "a", "operator": "<=", "right": "b", "constant": "-1"}]);
        });
        assert_eq!(refusal(&diagonal).pointer, "/diagonal_constraints");
        let subtraction = mutated(&base, |value| {
            value["subtractions"] = member_of("ZC-19")["subtractions"].clone();
        });
        assert_eq!(refusal(&subtraction).pointer, "/subtractions");
        let label = mutated(&base, |value| {
            value["time_progress"]["closure"] = json!("recompute-all-reachable-successors/v1");
        });
        assert_eq!(refusal(&label).pointer, "/time_progress/closure");
        assert!(TaskProductCertificate::from_wire(&base).is_ok());
    }

    /// Counts and integer strings: the 2^53 bound, floats, `-0`, `+1`,
    /// leading zeros, and zero or negative denominators.
    #[trace("FSpec-TC-371", "FSpec-FR-418-AC-7")]
    #[test]
    fn counts_and_integer_strings_follow_the_number_encoding() {
        let base = member_of("ZC-19");
        let jobs = |value: Value| mutated(&base, |doc| doc["queue_bounds"][0]["max_jobs"] = value);
        assert!(TaskProductCertificate::from_wire(&jobs(json!(9_007_199_254_740_991_u64))).is_ok());
        assert_eq!(
            refusal(&jobs(json!(9_007_199_254_740_992_u64))).reason,
            TaskProductShapeReason::NotCanonical
        );
        assert_eq!(
            refusal(&jobs(json!(1.0))).reason,
            TaskProductShapeReason::NotCanonical
        );
        assert_eq!(refusal(&jobs(json!(0))).pointer, "/queue_bounds/0/max_jobs");
        for spelling in ["01", "+1", "-0", "-1", "0", ""] {
            let value = mutated(&base, |doc| {
                doc["subtractions"][0]["constant"] = json!(spelling);
            });
            assert_eq!(
                refusal(&value).reason,
                TaskProductShapeReason::NotCanonical,
                "{spelling:?}"
            );
        }
        let number = mutated(&base, |doc| doc["subtractions"][0]["constant"] = json!(1));
        assert_eq!(refusal(&number).reason, TaskProductShapeReason::WrongKind);
        let diagonal = |constant: &str| {
            mutated(&base, |doc| {
                doc["diagonal_constraints"] =
                    json!([{"constant": constant, "left": "a", "operator": "<", "right": "b"}]);
            })
        };
        assert!(TaskProductCertificate::from_wire(&diagonal("-5")).is_ok());
        assert_eq!(
            refusal(&diagonal("-0")).reason,
            TaskProductShapeReason::NotCanonical
        );
        for (numerator, denominator) in [("4", "2"), ("1", "0"), ("1", "-1"), ("1", "+2")] {
            let value = mutated(&base, |doc| {
                doc["queue_bounds"][0]["interarrival"] =
                    json!({"numerator": numerator, "denominator": denominator});
            });
            assert_eq!(
                refusal(&value).reason,
                TaskProductShapeReason::NotCanonical,
                "{numerator}/{denominator}"
            );
        }
        let priority = |value: Value| {
            let mut template = member_of("ZC-19")["subtractions"][0]["transition"].clone();
            template["priority"] = value;
            TaskTransitionTemplate::from_wire(&template)
        };
        assert!(priority(json!(2)).is_ok());
        assert_eq!(
            priority(json!("2")).expect_err("kind").reason,
            TaskProductShapeReason::WrongKind
        );
        assert_eq!(
            priority(json!(-1)).expect_err("sign").reason,
            TaskProductShapeReason::NotCanonical
        );
    }

    /// Ceilings and subtraction constants carry any size.
    #[trace("FSpec-TC-371", "FSpec-FR-418-AC-7")]
    #[test]
    fn ceilings_and_constants_of_any_size_round_trip() {
        let huge = "340282366920938463463374607431768211456123";
        let value = mutated(&member_of("ZC-19"), |doc| {
            doc["clock_ceilings"] = json!([{"clock": "A.service", "maximum": huge}]);
            doc["subtractions"][0]["constant"] = json!(huge);
            doc["diagonal_constraints"] = json!([
                {"constant": "-1", "left": "a", "operator": "<", "right": "b"},
                {"constant": "0", "left": "a", "operator": "<=", "right": "b"},
                {"constant": "2", "left": "a", "operator": ">", "right": "b"},
                {"constant": huge, "left": "a", "operator": ">=", "right": "b"},
            ]);
        });
        let read = TaskProductCertificate::from_wire(&value).expect("reads");
        assert_eq!(read.clock_ceilings[0].maximum.to_string(), huge);
        assert_eq!(read.subtractions[0].constant.to_string(), huge);
        assert_eq!(read.to_wire().expect("writes"), value);
        let zero = mutated(&value, |doc| {
            doc["clock_ceilings"][0]["maximum"] = json!("0")
        });
        assert_eq!(refusal(&zero).reason, TaskProductShapeReason::NotCanonical);
        let bad = mutated(&value, |doc| {
            doc["diagonal_constraints"][0]["operator"] = json!("=")
        });
        assert_eq!(refusal(&bad).reason, TaskProductShapeReason::UnknownVariant);
    }

    fn template_with(release: Value) -> Value {
        let mut template = member_of("ZC-19")["subtractions"][0]["transition"].clone();
        template["release"] = release;
        template
    }

    /// FR-120-AC-39 and AC-40 (TC-471): the certificate source-transition reader reads
    /// an identity text as itself and any other string as a name, and refuses
    /// a member that is not a string.
    #[trace("TC-471", "FR-120-AC-39", "FR-120-AC-40")]
    #[test]
    fn the_source_transition_reader_reads_an_operation_string_by_fr_120() {
        let read = |operation: Value| {
            source_transition(
                &json!({"type": "transition", "operation": operation,
                        "receiver": null, "arguments": []}),
                "",
            )
        };
        for (written, identity) in [
            (r#""{}""#, r#""{}""#),
            ("tick", r#""tick""#),
            ("Cell::set", r#""Cell::set""#),
            (
                "ix://test/counters/Counter/increment",
                r#""ix://test/counters/Counter/increment""#,
            ),
            ("true", r#""true""#),
            ("false", r#""false""#),
            ("null", r#""null""#),
            ("1", r#""1""#),
            ("[1]", r#""[1]""#),
        ] {
            let transition =
                read(json!(written)).unwrap_or_else(|error| panic!("{written}: {error}"));
            assert_eq!(transition.operation(), identity, "{written}");
            let rewritten = source_transition_wire(&transition).expect("writes");
            assert_eq!(rewritten["operation"], written, "{written}");
        }
        // A declaration identity text still reads as itself; it is written back
        // as its `node` URI, the one spelling of FSpec FR-181.
        let object = r#"{"node":"ix://test/counters/Counter/increment","package":"test/counters"}"#;
        let transition = read(json!(object)).expect("an identity text");
        assert_eq!(transition.operation(), object);
        let rewritten = source_transition_wire(&transition).expect("writes");
        assert_eq!(
            rewritten["operation"],
            "ix://test/counters/Counter/increment"
        );
        for other in [json!({"name": "tick"}), json!(true), json!(1), json!([1])] {
            let refused = read(other.clone()).expect_err("not a string");
            assert_eq!(refused.reason, TaskProductShapeReason::WrongKind, "{other}");
            assert_eq!(refused.pointer, "/operation", "{other}");
        }
    }

    /// A `TypedValue` nested 100,000 deep checks on a 512 KiB stack, where it
    /// once met a depth cap, and a defect at the bottom is still refused.
    #[trace("FR-356-AC-5", "TC-902")]
    #[test]
    fn a_deeply_nested_typed_value_checks_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                for (leaf, accepted) in [
                    (json!({"type": "integer", "value": "1"}), true),
                    (json!({"type": "integer", "value": "01"}), false),
                ] {
                    let mut value = leaf;
                    for _ in 0..100_000 {
                        let mut wrapper = Map::new();
                        wrapper.insert("type".to_owned(), json!("option"));
                        wrapper.insert("value".to_owned(), value);
                        value = Value::Object(wrapper);
                    }
                    assert_eq!(typed_value(&value, "/v").is_ok(), accepted);
                    // serde_json drops recursively; discard it from a heap stack.
                    fsl_foundation::node_wire::discard_node_json(value);
                }
            })
            .expect("the thread starts")
            .join()
            .expect("the check does not overflow the stack");
    }

    /// Receivers and arguments are `TypedValue`s.
    #[trace("FSpec-TC-371", "FSpec-FR-418-AC-11")]
    #[test]
    fn a_receiver_or_argument_must_be_a_typed_value() {
        let identity = |receiver: Value, arguments: Value| {
            json!({"type": "transition", "operation": "Cell::set",
                   "receiver": receiver, "arguments": arguments})
        };
        let good = identity(
            json!({"type": "record", "name": "Cell", "fields": [
                {"name": "n", "value": {"type": "integer", "value": "1"}},
                {"name": "m", "value": null}]}),
            json!([{"type": "option", "value": null},
                   {"type": "set", "elements": [{"type": "text", "value": "x"}]},
                   {"type": "boolean", "value": true},
                   {"type": "float32", "bits": "3f800000"}]),
        );
        assert!(TaskTransitionTemplate::from_wire(&template_with(good)).is_ok());
        for bad in [
            identity(json!({"type": "x"}), json!([])),
            identity(json!({"type": "integer"}), json!([])),
            identity(json!({"type": "integer", "value": "01"}), json!([])),
            identity(json!(null), json!([{"type": "boolean", "value": 1}])),
            identity(json!(null), json!([{"type": "float32", "bits": "ZZ"}])),
            identity(
                json!(null),
                json!([{"type": "set", "elements": [{"type": "?"}]}]),
            ),
            identity(
                json!(null),
                json!([{"type": "text", "value": "a", "extra": 1}]),
            ),
        ] {
            assert!(
                TaskTransitionTemplate::from_wire(&template_with(bad.clone())).is_err(),
                "{bad}"
            );
        }
    }

    fn transition(operation: &str) -> ModelTransition {
        ModelTransition::new(operation.to_owned(), None, Vec::new(), IDENTITY_LIMITS)
            .expect("canonical identity")
    }

    /// A checked transition's declaration identity is spelled on the wire as
    /// one string and read back as the same identity; comparison is by that
    /// spelling.
    #[trace("FSpec-TC-371", "FSpec-FR-418-AC-11", "FR-120-AC-40")]
    #[test]
    fn source_transitions_compare_by_their_wire_spelling() {
        let node = transition(r#"{"node":"n1","package":"p"}"#);
        let named = transition(r#"{"name":"Task::release"}"#);
        let plain = transition(r#""Task::release""#);
        let wire = crate::task_source_transition_wire(&node).expect("wire");
        assert_eq!(wire["operation"], "n1");
        let read = source_transition(&wire, "").expect("reads");
        assert_eq!(
            read.operation(),
            r#""n1""#,
            "the context-free reader reads a name"
        );
        assert!(same_source_transition(&read, &node));
        assert!(!same_source_transition(&named, &plain));
        assert!(!same_source_transition(&node, &plain));
        let mut template = TaskTransitionTemplate::from_wire(&template_with(wire)).expect("reads");
        let mut other = template.clone();
        template.release = node;
        other.release = read;
        assert!(template.same_identity(&other));
    }

    /// Every spelling of one operation a checker meets (the checker's own
    /// declaration identity, the name a package-less reader reads its wire
    /// as, and that name restored through the checked package) is the same
    /// source transition as every other, and as none of another operation's.
    #[trace("TC-471", "FR-120-AC-40")]
    #[test]
    fn every_spelling_of_one_operation_is_the_same_source_transition() {
        let spellings = |declaration: &str| {
            let own = transition(declaration);
            let wire = crate::task_source_transition_wire(&own).expect("wire");
            let read = source_transition(&wire, "").expect("reads");
            let restored = crate::OperationIdentities::from_identity_texts([declaration])
                .restore(read.clone())
                .expect("restores");
            assert_eq!(restored, own, "the package restores the declaration");
            [own, read, restored]
        };
        let send = spellings(r#"{"node":"ix://p/M/Call/send","package":"p"}"#);
        let reply = spellings(r#"{"node":"ix://p/M/Call/reply","package":"p"}"#);
        let name = transition(r#""tick""#);
        let name_read = source_transition(
            &crate::task_source_transition_wire(&name).expect("wire"),
            "",
        )
        .expect("reads");
        for (left, right) in send
            .iter()
            .flat_map(|left| send.iter().map(move |right| (left, right)))
        {
            assert!(
                same_source_transition(left, right),
                "{} and {} spell one operation",
                left.operation(),
                right.operation()
            );
        }
        for (left, right) in send
            .iter()
            .flat_map(|left| reply.iter().map(move |right| (left, right)))
        {
            assert!(!same_source_transition(left, right));
            assert!(!same_source_transition(right, left));
        }
        assert!(same_source_transition(&name, &name_read));
        assert!(send
            .iter()
            .all(|spelling| !same_source_transition(spelling, &name)));
    }

    // FSpec FR-181 hex by hand: `c` is 63, the two characters `63` are 3633
    // and U+00E9 is c3a9.
    #[trace("TC-1160", "FR-267-AC-32")]
    #[test]
    fn a_source_transition_with_references_reads_back_as_written() {
        let reference = |identity: &str| {
            json!({"type": "reference",
                "universe": {"package": "p", "path": ["model", "object_type", "n"], "ordinal": 0},
                "object_type": {"owner_effective_type": null,
                    "original": {"package": "p", "node": "n"}},
                "identity": identity})
        };
        let wire = |receiver: &str, first: &str, second: &str| {
            json!({"type": "transition", "operation": "inc", "receiver": reference(receiver),
                "arguments": [reference(first), {"type": "set", "elements": [reference(second)]}]})
        };
        let text = |value: &Value| {
            String::from_utf8(
                filament_canonical::to_vec(value, IDENTITY_LIMITS).expect("canonical bytes"),
            )
            .expect("UTF-8")
        };
        let held = ModelTransition::new(
            r#""inc""#.to_owned(),
            Some(text(&reference("c"))),
            vec![
                text(&reference("63")),
                text(&json!({"type": "set", "elements": [reference("\u{e9}")]})),
            ],
            IDENTITY_LIMITS,
        )
        .expect("canonical identity");
        let written = source_transition_wire(&held).expect("writes");
        assert_eq!(written, wire("63", "3633", "c3a9"));
        assert_eq!(source_transition(&written, "").expect("reads"), held);
        for identity in ["c", "C3", "ff", ""] {
            assert!(
                source_transition(&wire(identity, "3633", "c3a9"), "").is_err(),
                "{identity:?}"
            );
        }
    }
}
