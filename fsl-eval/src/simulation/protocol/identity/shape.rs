// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-425 and FR-426 protocol identities. The same fields drive the borrowed
//! projection, retained keys and the supplied trace reader.

use super::{
    BusinessEffectOccurrence, ChannelIdentity, IdentityProjection, IdentityValue, Members,
    MemoryChoice, MemoryStepId, MessageOccurrence, ProtocolTransition, RecommendationIdentity,
    RegistrationKey, SendOutcome, SendRecord, StepKind, ThreadPath,
};
use ix_trace_rs::implements;

/// A closed object in the protocol wire grammar.
#[derive(Clone, Copy)]
pub struct Object {
    pub tag: Option<&'static str>,
    pub fields: &'static [Field],
}

/// A field's shape, independent of the state in which a step might run.
#[derive(Clone, Copy)]
pub enum Kind {
    Text,
    Ordinal,
    Typed,
    Reference,
    Arguments,
    Steps,
    Entries,
    Outcome,
    Displaced,
    Ordering,
    Object(Object),
    Choice,
}

type Read = for<'a> fn(&'a ProtocolTransition) -> Option<IdentityValue<'a>>;

/// Ordinary fields belong to a nested projection. Transition fields also
/// carry the accessor that emits their value for an actual step.
#[derive(Clone, Copy)]
pub struct Field {
    pub name: &'static str,
    pub kind: Kind,
    pub optional: bool,
    read: Option<Read>,
}

impl Field {
    pub(super) const fn required(name: &'static str, kind: Kind) -> Self {
        Self {
            name,
            kind,
            optional: false,
            read: None,
        }
    }

    const fn optional(mut self) -> Self {
        self.optional = true;
        self
    }

    const fn using(mut self, read: Read) -> Self {
        self.read = Some(read);
        self
    }
}

use Field as F;
use IdentityValue as V;
use Kind::{Ordinal, Text, Typed};

pub const BRANCH: [Field; 3] = [
    F::required("node", Text),
    F::required("branch", Text),
    F::required("ordinal", Ordinal),
];
pub const COMPENSATION: [Field; 2] = [
    F::required("template", Text),
    F::required("ordinal", Ordinal),
];
pub(super) const PATH: [Field; 2] = [
    F::required("instance", Ordinal),
    F::required("steps", Kind::Steps),
];
const PATH_KIND: Kind = Kind::Object(Object {
    tag: ThreadPath::TAG,
    fields: &PATH,
});
pub(super) const OCCURRENCE: [Field; 4] = [
    F::required("instance", Ordinal),
    F::required("node", Text),
    F::required("path", PATH_KIND),
    F::required("ordinal", Ordinal),
];
const MESSAGE_KIND: Kind = Kind::Object(Object {
    tag: MessageOccurrence::TAG,
    fields: &OCCURRENCE,
});
pub(super) const REGISTRATION_FIELDS: [Field; 3] = [
    F::required("template", Text),
    F::required("thread", PATH_KIND),
    F::required("ordinal", Ordinal),
];
pub(super) const CHANNEL_FIELDS: [Field; 2] =
    [F::required("name", Text), F::required("instance", Ordinal)];
pub(in crate::simulation::protocol) const MEMORY: [Field; 3] = [
    F::required("model", Text),
    F::required("step", Text),
    F::required("thread", PATH_KIND),
];
pub const CHOICE: [Field; 2] = [
    F::required("read_depth", Ordinal).optional(),
    F::required("slot_depth", Ordinal).optional(),
];

const QUEUE_TAG: &str = "queue-entry";
const QUEUE_FIELDS: [Field; 3] = [
    F::required("message", MESSAGE_KIND),
    F::required("delivery", Ordinal),
    F::required("payload", Typed),
];
pub const QUEUE: Object = Object {
    tag: Some(QUEUE_TAG),
    fields: &QUEUE_FIELDS,
};

pub const ENTRY: Object = Object {
    tag: None,
    fields: super::send_record::ENTRY_FIELDS,
};

#[implements("FR-941-AC-10")]
pub fn send_record(interval: bool) -> Object {
    Object {
        tag: SendRecord::TAG,
        fields: super::send_record::send_fields(interval),
    }
}

#[implements("FR-941-AC-10")]
pub fn outcome(text: &str) -> bool {
    [
        SendOutcome::Accepted,
        SendOutcome::Rejected,
        SendOutcome::Lost,
    ]
    .into_iter()
    .any(|outcome| text == outcome.text())
}

#[implements("FR-941-AC-10")]
pub(in crate::simulation::protocol) fn emit_fields<'a, E, const N: usize>(
    fields: &[Field; N],
    values: [Option<IdentityValue<'a>>; N],
    mut emit: impl FnMut(&'static str, IdentityValue<'a>) -> Result<(), E>,
) -> Result<(), E> {
    for (field, value) in fields.iter().zip(values) {
        if let Some(value) = value {
            emit(field.name, value)?;
        }
    }
    Ok(())
}

pub const MEMORY_CHOICE_OBJECT: Object = Object {
    tag: MemoryChoice::TAG,
    fields: &CHOICE,
};
#[implements("FR-941-AC-10")]
pub fn path_step(compensation: bool) -> Object {
    Object {
        tag: super::PathStep::TAG,
        fields: if compensation { &COMPENSATION } else { &BRANCH },
    }
}
#[implements("FR-941-AC-10")]
pub fn ordering(text: &str) -> bool {
    use super::AccessOrdering::{AcqRel, Acquire, Relaxed, Release, SeqCst};
    [Relaxed, Acquire, Release, AcqRel, SeqCst]
        .into_iter()
        .any(|o| o.label() == text)
}

#[implements("FR-941-AC-10")]
pub(in crate::simulation::protocol) fn queue_entry(
    message: &MessageOccurrence,
    delivery: u64,
    payload: super::Enc,
) -> super::Enc {
    let [message_field, delivery_field, payload_field] = QUEUE_FIELDS;
    super::Enc::tagged(
        QUEUE_TAG,
        vec![
            (message_field.name, message.enc()),
            (delivery_field.name, super::Enc::text(delivery.to_string())),
            (payload_field.name, payload),
        ],
    )
}

// The presence rules concern complete steps. A boundary cut can still
// project the fields known so far without inventing a message or payload.
const STEP: Field = F::required("step", Text).using(|step| Some(V::Text(step.kind.text())));
const THREAD: Field = F::required("thread", PATH_KIND).using(|step| step.thread().map(V::Thread));
const NODE: Field = F::required("node", Text).using(|step| step.node().map(V::Text));
const ACTOR: Field = F::required("actor", Kind::Reference)
    .optional()
    .using(|step| step.actor().map(|actor| V::Reference(&actor.object)));
const MESSAGE: Field = F::required("message", MESSAGE_KIND).using(|step| {
    step.message()
        .or_else(|| step.received_delivery().map(|d| d.message()))
        .map(V::Message)
});
const DELIVERY: Field = F::required("delivery", Ordinal)
    .using(|step| step.received_delivery().map(|d| V::Ordinal(d.index())));
const EFFECT: Field = F::required(
    "effect_occurrence",
    Kind::Object(Object {
        tag: BusinessEffectOccurrence::TAG,
        fields: &OCCURRENCE,
    }),
)
.optional()
.using(|step| step.business_effect().map(V::Effect));
const OPERATION: Field = F::required("operation", Text).using(|step| match &step.members {
    Members::Attempt { operation, .. }
    | Members::Recommendation { operation, .. }
    | Members::CAttempt { operation, .. } => Some(V::Text(operation)),
    _ => None,
});
const RECEIVER: Field =
    F::required("receiver", Kind::Reference).using(|step| match &step.members {
        Members::Attempt { receiver, .. }
        | Members::Recommendation { receiver, .. }
        | Members::CAttempt { receiver, .. } => Some(V::Tree(receiver)),
        _ => None,
    });
const ARGUMENTS: Field =
    F::required("arguments", Kind::Arguments).using(|step| match &step.members {
        Members::Attempt { arguments, .. }
        | Members::Recommendation { arguments, .. }
        | Members::CAttempt { arguments, .. } => Some(V::Trees(arguments)),
        _ => None,
    });
const MEMORY_CHOICE: Field = F::required("memory_choice", Kind::Choice)
    .optional()
    .using(|step| step.memory_choice().map(V::Choice));
const RECORD: Field = F::required("record", Typed).using(|step| match &step.members {
    Members::Record { record, .. }
    | Members::COutcome { record, .. }
    | Members::CAttempt { record, .. } => Some(V::Tree(record)),
    Members::CEnd { record, .. } => record.as_ref().map(V::Tree),
    _ => None,
});
const COUNT: Field = F::required("count", Ordinal)
    .optional()
    .using(|step| match &step.members {
        Members::Record { count, .. } => count.map(V::Ordinal),
        _ => None,
    });
const CHANNEL: Field = F::required(
    "channel",
    Kind::Object(Object {
        tag: ChannelIdentity::TAG,
        fields: &CHANNEL_FIELDS,
    }),
)
.using(|step| {
    step.channel_queue()
        .map(|(name, instance)| V::Channel(name, instance))
});
const QUEUED: Field = F::required("entry", Kind::Object(QUEUE)).using(|step| match &step.members {
    Members::Channel { entry, .. } => Some(V::Tree(entry)),
    _ => None,
});
const MEMORY_STEP: Field = F::required(
    "memory_step",
    Kind::Object(Object {
        tag: MemoryStepId::TAG,
        fields: &MEMORY,
    }),
)
.using(|step| step.memory_step().map(V::Memory));
const ORDERING: Field = F::required("ordering", Kind::Ordering).using(|step| match &step.members {
    Members::Fence { ordering } => Some(V::Text(ordering.label())),
    _ => None,
});
const TEMPLATE: Field = F::required("template", Text).using(|step| match &step.members {
    Members::CAttempt { template, .. }
    | Members::COutcome { template, .. }
    | Members::CEnd { template, .. } => Some(V::Text(template)),
    _ => None,
});
const REGISTRATION: Field = F::required(
    "registration",
    Kind::Object(Object {
        tag: RegistrationKey::TAG,
        fields: &REGISTRATION_FIELDS,
    }),
)
.using(|step| step.registration().map(V::Registration));
const ROLE: Field = F::required("role", Text).using(|step| match &step.members {
    Members::Role { role, .. } | Members::Recommendation { role, .. } => Some(V::Text(role)),
    _ => None,
});
const OBJECT: Field = F::required("object", Kind::Reference).using(|step| match &step.members {
    Members::Role { object, .. } => Some(V::Reference(object)),
    _ => None,
});
const INSTANCE: Field = F::required("instance", Ordinal).using(|step| match &step.members {
    Members::Role { instance, .. } => Some(V::Ordinal(*instance)),
    Members::Recommendation { .. } => Some(
        step.thread()
            .map_or(V::Unsupported("a-recommendation-has-a-thread"), |t| {
                V::Ordinal(t.instance)
            }),
    ),
    _ => None,
});
pub(super) const RECOMMENDATION_FIELDS: &[Field] =
    &[NODE, ROLE, INSTANCE, OPERATION, RECEIVER, ARGUMENTS, ACTOR];
const RECOMMENDATION: Field = F::required(
    "recommendation",
    Kind::Object(Object {
        tag: RecommendationIdentity::TAG,
        fields: RECOMMENDATION_FIELDS,
    }),
)
.using(|step| Some(V::Recommendation(step)));

#[implements("FR-941-AC-10")]
pub(super) fn fields(kind: StepKind) -> &'static [Field] {
    match kind {
        StepKind::Attempt => &[
            STEP,
            THREAD,
            NODE,
            ACTOR,
            OPERATION,
            RECEIVER,
            ARGUMENTS,
            MEMORY_CHOICE,
        ],
        StepKind::Recommend => &[
            STEP,
            THREAD,
            NODE,
            ACTOR,
            OPERATION,
            RECEIVER,
            ARGUMENTS,
            RECOMMENDATION,
        ],
        StepKind::Event => &[STEP, THREAD, NODE, ACTOR, EFFECT, RECORD],
        StepKind::Send => &[STEP, THREAD, NODE, ACTOR, MESSAGE, RECORD, COUNT],
        StepKind::Receive => &[STEP, THREAD, NODE, ACTOR, MESSAGE, DELIVERY, RECORD],
        StepKind::Fork | StepKind::Join | StepKind::Timeout => &[STEP, THREAD, NODE],
        StepKind::Finish => &[STEP, THREAD, NODE, RECORD],
        StepKind::Fence => &[STEP, THREAD, NODE, ORDERING],
        StepKind::CAttempt => &[
            STEP,
            THREAD,
            ACTOR,
            OPERATION,
            RECEIVER,
            ARGUMENTS,
            RECORD,
            TEMPLATE,
            REGISTRATION,
        ],
        StepKind::CFail | StepKind::CTimeout => {
            &[STEP, THREAD, ACTOR, TEMPLATE, REGISTRATION, RECORD]
        }
        StepKind::CExpire => &[STEP, THREAD, TEMPLATE, REGISTRATION],
        StepKind::CEnd => &[STEP, THREAD, TEMPLATE, REGISTRATION, OPTIONAL_RECORD],
        StepKind::Duplicate | StepKind::Lose => &[STEP, CHANNEL, QUEUED],
        StepKind::Spawn | StepKind::Retire => &[STEP, ROLE, OBJECT, INSTANCE],
        StepKind::Activate => &[STEP, RECORD],
        StepKind::Memory => &[STEP, MEMORY_STEP],
    }
}
const OPTIONAL_RECORD: Field = RECORD.optional();

#[implements("FR-941-AC-10")]
pub(super) fn project<'a, E>(
    step: &'a ProtocolTransition,
    fields: &[Field],
    mut emit: impl FnMut(&'static str, IdentityValue<'a>) -> Result<(), E>,
) -> Result<(), E> {
    for field in fields {
        if let Some(value) = field.read.and_then(|read| read(step)) {
            emit(field.name, value)?;
        }
    }
    Ok(())
}

/// Look up the projection by its emitted discriminant.
#[implements("FR-941-AC-10")]
pub fn transition(text: &str) -> Option<Object> {
    let kind = StepKind::ALL.into_iter().find(|kind| kind.text() == text)?;
    Some(Object {
        tag: ProtocolTransition::TAG,
        fields: fields(kind),
    })
}
