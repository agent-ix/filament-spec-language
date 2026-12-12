// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-920's shared General region control and complete-key wire admission.
//! These codecs establish no source geometry, probability law or sharpness.

use super::ModelKeyScope;
use super::{ProbabilityDocumentError, ProbabilityDocumentLimits, ProbabilityProductKey};
use crate::Schedule;
use base64::engine::general_purpose::URL_SAFE_NO_PAD;
use base64::Engine;
use filament_canonical::{Encode, Node, NodeRef, Sink, Writer};
use fsl_eval::simulation::model::ModelKeyError;
use fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentLimitsExt as _;
use fsl_replay_base::product_action::ScheduleExt as _;
use ix_trace_rs::implements;
use serde_json::Value;

mod envelope;
pub(in crate::probability_certificate) use super::timed::{
    check_general_long_run as check, replay_general_long_run as replay,
};
pub(super) use envelope::read_reset_with_budget;
#[cfg(test)]
use envelope::read_with_budget;
pub(super) use envelope::{identity_with_budget, read_with_metadata};
pub use envelope::{
    read_general_long_run_probability_certificate,
    read_general_long_run_reset_probability_certificate,
    write_general_long_run_probability_certificate,
    write_general_long_run_reset_probability_certificate, GeneralLongRunDocument,
    ProbabilityLimitReading,
};

/// The seven closed General monitor stages. References retain complete native
/// keys; schedules retain their original raw canonical owner.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum GeneralLongRunControl {
    /// An original actual position.
    Ready {
        /// Predicate held at this position.
        held: bool,
    },
    /// Free waiting before the current plan is committed.
    Free {
        /// Predicate inherited from the actual position.
        held: bool,
        /// The original ready position, never a later free-wait position.
        ready: ProbabilityProductKey,
    },
    /// The full current Given vector, public before any free proposal.
    Given {
        /// Predicate inherited from the actual position.
        held: bool,
        /// Original ready position.
        ready: ProbabilityProductKey,
        /// Complete Given vector in strictly increasing Schedule order.
        given: Vec<(Schedule, u64)>,
    },
    /// Committed original minimum tie at the actual pre-fire corner.
    Fire {
        /// Predicate inherited from the actual position.
        held: bool,
        /// Original ready position.
        ready: ProbabilityProductKey,
        /// Immutable complete Given vector.
        given: Vec<(Schedule, u64)>,
        /// Original nonempty minimum tie in strictly increasing Schedule order.
        tie: Vec<Schedule>,
    },
    /// Physical waiting under one committed plan.
    Wait {
        /// Predicate inherited from the actual position.
        held: bool,
        /// Immutable target fire key.
        fire: ProbabilityProductKey,
    },
    /// Remaining due identities, retaining the original fire law.
    Tied {
        /// Predicate at the latest actual position.
        held: bool,
        /// Original fire key, never a previous tied key.
        fire: ProbabilityProductKey,
        /// Nonempty remaining due identities in strictly increasing order.
        remaining: Vec<Schedule>,
    },
    /// One selected operation with its public pending draw in the key.
    Operation {
        /// Predicate inherited from the physical pre-position.
        held: bool,
        /// Complete physical pre-position.
        physical_pre: ProbabilityProductKey,
        /// Original operation identity, including nonrandom arguments.
        identity: Box<Schedule>,
    },
}

#[derive(Clone, Copy)]
enum Stage {
    Ready,
    Free,
    Given,
    Fire,
    Wait,
    Tied,
    Operation,
}

impl Stage {
    fn read(text: &str) -> Result<Self, ModelKeyError> {
        match text {
            "region-ready" => Ok(Self::Ready),
            "region-free" => Ok(Self::Free),
            "region-given" => Ok(Self::Given),
            "region-fire" => Ok(Self::Fire),
            "region-wait" => Ok(Self::Wait),
            "region-tied" => Ok(Self::Tied),
            "region-operation" => Ok(Self::Operation),
            _ => Err(ModelKeyError::Unsupported("General monitor stage")),
        }
    }
    fn text(self) -> &'static str {
        match self {
            Self::Ready => "region-ready",
            Self::Free => "region-free",
            Self::Given => "region-given",
            Self::Fire => "region-fire",
            Self::Wait => "region-wait",
            Self::Tied => "region-tied",
            Self::Operation => "region-operation",
        }
    }
    fn arity(self) -> usize {
        match self {
            Self::Ready => 3,
            Self::Free | Self::Wait => 4,
            Self::Given | Self::Tied | Self::Operation => 5,
            Self::Fire => 6,
        }
    }
}

/// Native copy and codec operations retained by replay.
pub trait NativeGeneralLongRunControl: Sized {
    /// Copy every owned control member through the original caller's key
    /// admission and the existing canonical Schedule constructor.
    ///
    /// # Errors
    /// Original work, storage, capacity, encoding and cancellation refusals.
    /// As in ordinary Clone, the admitted operation's Box allocation remains
    /// subject to the host allocator's behavior.
    fn clone_with_budget(
        &self,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        budget: &mut dyn fsl_eval::simulation::model::ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<Self, ModelKeyError>;

    /// Validate and write the closed monitor. Complete references are admitted
    /// structurally; source membership and immutable-law comparison are separate.
    fn to_json(&self) -> Result<Value, ProbabilityDocumentError>;

    /// Read a closed General monitor using the caller's existing byte limits.
    /// No field here authenticates a source clock, draw or probability law.
    fn from_json(
        value: &Value,
        limits: ProbabilityDocumentLimits,
    ) -> Result<Self, ProbabilityDocumentError>;

    /// Admit an existing complete General key's canonical octets and return its
    /// typed monitor. Original binding and activation bytes are retained.
    fn from_key(
        key: &ProbabilityProductKey,
        limits: ProbabilityDocumentLimits,
    ) -> Result<Self, ProbabilityDocumentError>;

    /// Read a native key's typed control under its original caller admission.
    ///
    /// # Errors
    /// Original caller denial, cancellation, byte limits and malformed syntax.
    fn from_key_with_budget(
        key: &ProbabilityProductKey,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        budget: &mut dyn fsl_eval::simulation::model::ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<Self, ModelKeyError>;

    /// Read complete unpadded KeyText through the existing eight-slot native
    /// owner, with this family's explicit admission instead of legacy admission.
    fn read_key(
        text: &str,
        limits: ProbabilityDocumentLimits,
    ) -> Result<ProbabilityProductKey, ProbabilityDocumentError>;

    /// Read a complete General key under the original caller's key admission.
    ///
    /// # Errors
    /// Caller denial, cancellation and canonical representation failures remain distinct.
    fn read_key_with_budget(
        text: &str,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        budget: &mut dyn fsl_eval::simulation::model::ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<ProbabilityProductKey, ModelKeyError>;
}

impl NativeGeneralLongRunControl for GeneralLongRunControl {
    /// Copy every owned control member through the original caller's key
    /// admission and the existing canonical Schedule constructor.
    ///
    /// # Errors
    /// Original work, storage, capacity, encoding and cancellation refusals.
    /// As in ordinary Clone, the admitted operation's Box allocation remains
    /// subject to the host allocator's behavior.
    #[implements("FR-204-AC-45")]
    fn clone_with_budget(
        &self,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        budget: &mut dyn fsl_eval::simulation::model::ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<Self, ModelKeyError> {
        let scope = ModelKeyScope::new(identity, budget, cancel);
        scope.work(1)?;
        let key = |key: &ProbabilityProductKey| -> Result<ProbabilityProductKey, ModelKeyError> {
            scope.work(key.as_bytes().len())?;
            let mut bytes = scope.vector(key.as_bytes().len())?;
            bytes.extend_from_slice(key.as_bytes());
            Ok(ProbabilityProductKey::from_canonical_bytes(bytes))
        };
        let schedule = |schedule: &Schedule| -> Result<Schedule, ModelKeyError> {
            let document = scope.read(schedule.as_bytes())?;
            Schedule::from_node_with_scope(document.root(), &scope)
        };
        let given = |rows: &[(Schedule, u64)]| -> Result<Vec<(Schedule, u64)>, ModelKeyError> {
            let mut copied = scope.vector(rows.len())?;
            for (identity, delay) in rows {
                scope.work(1)?;
                copied.push((schedule(identity)?, *delay));
            }
            Ok(copied)
        };
        let due = |identities: &[Schedule]| -> Result<Vec<Schedule>, ModelKeyError> {
            let mut copied = scope.vector(identities.len())?;
            for identity in identities {
                scope.work(1)?;
                copied.push(schedule(identity)?);
            }
            Ok(copied)
        };
        let copied = match self {
            Self::Ready { held } => Self::Ready { held: *held },
            Self::Free { held, ready } => Self::Free {
                held: *held,
                ready: key(ready)?,
            },
            Self::Given {
                held,
                ready,
                given: rows,
            } => Self::Given {
                held: *held,
                ready: key(ready)?,
                given: given(rows)?,
            },
            Self::Fire {
                held,
                ready,
                given: rows,
                tie,
            } => Self::Fire {
                held: *held,
                ready: key(ready)?,
                given: given(rows)?,
                tie: due(tie)?,
            },
            Self::Wait { held, fire } => Self::Wait {
                held: *held,
                fire: key(fire)?,
            },
            Self::Tied {
                held,
                fire,
                remaining,
            } => Self::Tied {
                held: *held,
                fire: key(fire)?,
                remaining: due(remaining)?,
            },
            Self::Operation {
                held,
                physical_pre,
                identity,
            } => {
                let physical_pre = key(physical_pre)?;
                let identity = schedule(identity)?;
                scope.reserve(std::mem::size_of::<Schedule>())?;
                Self::Operation {
                    held: *held,
                    physical_pre,
                    identity: Box::new(identity),
                }
            }
        };
        scope.poll()?;
        Ok(copied)
    }

    /// Validate and write the closed monitor. Complete references are admitted
    /// structurally; source membership and immutable-law comparison are separate.
    #[implements("FR-920-AC-11", "FSpec-FR-725-AC-14")]
    fn to_json(&self) -> Result<Value, ProbabilityDocumentError> {
        let bytes = with_default_admission(transport_limits(), |scope| {
            let bytes = scope.encode(&ControlEvents {
                control: self,
                bytes: scope.identity.input_bytes,
            })?;
            let parsed = scope.read(&bytes)?;
            from_node_with_scope(parsed.root(), scope)?;
            Ok(bytes)
        })?;
        serde_json::from_slice(&bytes).map_err(|_| ProbabilityDocumentError::Malformed)
    }

    /// Read a closed General monitor using the caller's existing byte limits.
    /// No field here authenticates a source clock, draw or probability law.
    #[implements("FR-920-AC-11", "FSpec-FR-725-AC-14")]
    fn from_json(
        value: &Value,
        limits: ProbabilityDocumentLimits,
    ) -> Result<Self, ProbabilityDocumentError> {
        with_default_admission(limits, |scope| {
            let bytes = scope.encode(value)?;
            let parsed = scope.read(&bytes)?;
            from_node_with_scope(parsed.root(), scope)
        })
    }

    /// Admit an existing complete General key's canonical octets and return its
    /// typed monitor. Original binding and activation bytes are retained.
    #[implements("FR-920-AC-11", "FR-196-AC-28", "FSpec-FR-725-AC-14")]
    #[implements("FR-921-AC-32")]
    fn from_key(
        key: &ProbabilityProductKey,
        limits: ProbabilityDocumentLimits,
    ) -> Result<Self, ProbabilityDocumentError> {
        with_default_admission(limits, |scope| {
            let parsed = scope.read(key.as_bytes())?;
            super::key::admit_general_node_with_scope(parsed.root(), scope)
        })
    }

    /// Read a native key's typed control under its original caller admission.
    ///
    /// # Errors
    /// Original caller denial, cancellation, byte limits and malformed syntax.
    #[implements("FR-196-AC-28", "FR-920-AC-11", "FSpec-FR-725-AC-14")]
    fn from_key_with_budget(
        key: &ProbabilityProductKey,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        budget: &mut dyn fsl_eval::simulation::model::ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<Self, ModelKeyError> {
        let scope = ModelKeyScope::new(identity, budget, cancel);
        let parsed = scope.read(key.as_bytes())?;
        super::key::admit_general_node_with_scope(parsed.root(), &scope)
    }

    /// Read complete unpadded KeyText through the existing eight-slot native
    /// owner, with this family's explicit admission instead of legacy admission.
    #[implements("FR-920-AC-11", "FR-196-AC-28", "FSpec-FR-725-AC-14")]
    #[implements("FR-921-AC-32")]
    fn read_key(
        text: &str,
        limits: ProbabilityDocumentLimits,
    ) -> Result<ProbabilityProductKey, ProbabilityDocumentError> {
        with_default_admission(limits, |scope| {
            read_key_with_scope(text, scope).map(|(key, _)| key)
        })
    }

    /// Read a complete General key under the original caller's key admission.
    ///
    /// # Errors
    /// Caller denial, cancellation and canonical representation failures remain distinct.
    #[implements("FR-920-AC-11", "FR-196-AC-28", "FSpec-FR-725-AC-14")]
    fn read_key_with_budget(
        text: &str,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        budget: &mut dyn fsl_eval::simulation::model::ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<ProbabilityProductKey, ModelKeyError> {
        read_key_with_scope(text, &ModelKeyScope::new(identity, budget, cancel)).map(|(key, _)| key)
    }
}

impl GeneralLongRunControl {
    /// The held predicate; an inactive instance uses the false sentinel.
    #[implements("FR-920-AC-11", "FSpec-FR-725-AC-14")]
    pub fn held(&self) -> bool {
        match self {
            Self::Ready { held }
            | Self::Free { held, .. }
            | Self::Given { held, .. }
            | Self::Fire { held, .. }
            | Self::Wait { held, .. }
            | Self::Tied { held, .. }
            | Self::Operation { held, .. } => *held,
        }
    }
}

#[implements("FR-196-AC-28", "FR-920-AC-11", "FSpec-FR-725-AC-14")]
pub(crate) fn from_node_with_scope(
    node: NodeRef<'_>,
    scope: &ModelKeyScope<'_>,
) -> Result<GeneralLongRunControl, ModelKeyError> {
    scope.work(1)?;
    let Node::Array(parts) = node.node() else {
        return Err(bad_control());
    };
    let part = |index| parts.clone().nth(index).ok_or_else(bad_control);
    if !matches!(part(0)?.node(), Node::String("delay-long-run")) {
        return Err(bad_control());
    }
    let Node::String(stage) = part(1)?.node() else {
        return Err(bad_control());
    };
    let stage = Stage::read(stage)?;
    if parts.len() != stage.arity() {
        return Err(bad_control());
    }
    let Node::Bool(held) = part(2)?.node() else {
        return Err(bad_control());
    };
    if matches!(stage, Stage::Ready) {
        return Ok(GeneralLongRunControl::Ready { held });
    }
    let Node::String(text) = part(3)?.node() else {
        return Err(bad_control());
    };
    let (reference, control) = read_key_with_scope(text, scope)?;
    match stage {
        Stage::Free | Stage::Given | Stage::Fire
            if !matches!(control, GeneralLongRunControl::Ready { .. }) =>
        {
            return Err(bad_control())
        }
        Stage::Wait | Stage::Tied if !matches!(control, GeneralLongRunControl::Fire { .. }) => {
            return Err(bad_control())
        }
        _ => {}
    }
    Ok(match stage {
        Stage::Ready => return Err(bad_control()),
        Stage::Free => GeneralLongRunControl::Free {
            held,
            ready: reference,
        },
        Stage::Given => GeneralLongRunControl::Given {
            held,
            ready: reference,
            given: given_from_node(part(4)?, scope)?,
        },
        Stage::Fire => GeneralLongRunControl::Fire {
            held,
            ready: reference,
            given: given_from_node(part(4)?, scope)?,
            tie: due_from_node(part(5)?, scope)?,
        },
        Stage::Wait => GeneralLongRunControl::Wait {
            held,
            fire: reference,
        },
        Stage::Tied => GeneralLongRunControl::Tied {
            held,
            fire: reference,
            remaining: due_from_node(part(4)?, scope)?,
        },
        Stage::Operation => {
            scope.reserve(std::mem::size_of::<Schedule>())?;
            GeneralLongRunControl::Operation {
                held,
                physical_pre: reference,
                identity: Box::new(Schedule::from_node_with_scope(part(4)?, scope)?),
            }
        }
    })
}

#[implements("FR-920-AC-11", "FSpec-FR-725-AC-14")]
pub(crate) fn validate_monitor(
    value: &Value,
) -> Result<GeneralLongRunControl, ProbabilityDocumentError> {
    GeneralLongRunControl::from_json(value, transport_limits())
}

#[implements("FR-920-AC-11", "FSpec-FR-725-AC-14")]
pub(crate) fn validate_key(key: &ProbabilityProductKey) -> Result<(), ProbabilityDocumentError> {
    GeneralLongRunControl::read_key(&URL_SAFE_NO_PAD.encode(key.as_bytes()), transport_limits())
        .map(|_| ())
}

fn bad_control() -> ModelKeyError {
    ModelKeyError::Unsupported("closed General control or complete key")
}

#[implements("FR-920-AC-11", "FR-196-AC-28", "FSpec-FR-725-AC-14")]
fn with_default_admission<T>(
    limits: ProbabilityDocumentLimits,
    operation: impl FnOnce(&ModelKeyScope<'_>) -> Result<T, ModelKeyError>,
) -> Result<T, ProbabilityDocumentError> {
    let cancel = filament_exact::Cancel::new();
    let mut meter = limits.accounting_meter(&cancel);
    let mut storage = 0;
    let mut admission = super::super::ProbabilityKeyAdmission::new(
        &mut meter,
        &mut storage,
        limits.storage_bytes,
        &cancel,
    );
    let identity = filament_semantic_value::identity_limits::IdentityLimits {
        input_bytes: limits.bytes,
    };
    let result = operation(&ModelKeyScope::new(identity, &mut admission, &cancel));
    result.map_err(|error| match error {
        ModelKeyError::Unsupported(_) => ProbabilityDocumentError::Malformed,
        other => admission.refusal(other),
    })
}

#[implements("FR-196-AC-28", "FR-920-AC-11", "FSpec-FR-725-AC-14")]
fn read_key_with_scope(
    text: &str,
    scope: &ModelKeyScope<'_>,
) -> Result<(ProbabilityProductKey, GeneralLongRunControl), ModelKeyError> {
    scope.work(text.len())?;
    let remainder = match text.len() % 4 {
        0 => 0,
        2 => 1,
        3 => 2,
        _ => return Err(bad_control()),
    };
    let length = (text.len() / 4)
        .checked_mul(3)
        .and_then(|length| length.checked_add(remainder))
        .ok_or(ModelKeyError::SizeOverflow)?;
    if u64::try_from(length).map_err(|_| ModelKeyError::SizeOverflow)? > scope.identity.input_bytes
    {
        return Err(ModelKeyError::Encoding(
            fsl_eval::simulation::EncodingRefusal::Limit(
                fsl_foundation::diagnostic::LimitExceeded::new(
                    fsl_foundation::Setting::IdentityInputBytes,
                    scope.identity.input_bytes,
                    u128::try_from(length).unwrap_or(u128::MAX),
                ),
            ),
        ));
    }
    let mut bytes = scope.vector(length)?;
    bytes.resize(length, 0);
    let decoded = URL_SAFE_NO_PAD
        .decode_slice(text, &mut bytes)
        .map_err(|_| bad_control())?;
    if decoded != length {
        return Err(bad_control());
    }
    let key = ProbabilityProductKey::from_canonical_bytes(bytes);
    let parsed = scope.read(key.as_bytes())?;
    let control = super::key::admit_general_node_with_scope(parsed.root(), scope)?;
    Ok((key, control))
}

#[implements("FR-196-AC-28", "FR-920-AC-11", "FSpec-FR-725-AC-14")]
fn given_from_node(
    node: NodeRef<'_>,
    scope: &ModelKeyScope<'_>,
) -> Result<Vec<(Schedule, u64)>, ModelKeyError> {
    let Node::Array(rows) = node.node() else {
        return Err(bad_control());
    };
    let mut given: Vec<(Schedule, u64)> = scope.vector(rows.len())?;
    for row in rows {
        scope.work(1)?;
        let Node::Array(mut pair) = row.node() else {
            return Err(bad_control());
        };
        if pair.len() != 2 {
            return Err(bad_control());
        }
        let schedule = Schedule::from_node_with_scope(pair.next().ok_or_else(bad_control)?, scope)?;
        let delay = count_node(pair.next().ok_or_else(bad_control)?, scope)?;
        if let Some((previous, _)) = given.last() {
            if !scope
                .compare(previous.as_bytes(), schedule.as_bytes())?
                .is_lt()
            {
                return Err(bad_control());
            }
        }
        given.push((schedule, delay));
    }
    Ok(given)
}

#[implements("FR-196-AC-28", "FR-920-AC-11", "FSpec-FR-725-AC-14")]
fn due_from_node(
    node: NodeRef<'_>,
    scope: &ModelKeyScope<'_>,
) -> Result<Vec<Schedule>, ModelKeyError> {
    let Node::Array(rows) = node.node() else {
        return Err(bad_control());
    };
    if rows.len() == 0 {
        return Err(bad_control());
    }
    let mut due: Vec<Schedule> = scope.vector(rows.len())?;
    for row in rows {
        scope.work(1)?;
        let schedule = Schedule::from_node_with_scope(row, scope)?;
        if let Some(previous) = due.last() {
            if !scope
                .compare(previous.as_bytes(), schedule.as_bytes())?
                .is_lt()
            {
                return Err(bad_control());
            }
        }
        due.push(schedule);
    }
    Ok(due)
}

pub(in crate::probability_certificate) fn count_node(
    node: NodeRef<'_>,
    scope: &ModelKeyScope<'_>,
) -> Result<u64, ModelKeyError> {
    let Node::String(text) = node.node() else {
        return Err(bad_control());
    };
    scope.work(text.len())?;
    if text.is_empty()
        || text.len() > 1 && text.starts_with('0')
        || !text.bytes().all(|byte| byte.is_ascii_digit())
    {
        return Err(bad_control());
    }
    text.parse().map_err(|_| bad_control())
}

/// One borrowed emitter for typed General monitors; it creates no JSON tree.
pub(in crate::probability_certificate) struct ControlEvents<'a> {
    pub(in crate::probability_certificate) control: &'a GeneralLongRunControl,
    pub(in crate::probability_certificate) bytes: u64,
}

impl Encode for ControlEvents<'_> {
    #[implements("FR-196-AC-28", "FR-920-AC-11", "FSpec-FR-725-AC-14")]
    fn encode_into<S: Sink + ?Sized>(
        &self,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        let stage = match self.control {
            GeneralLongRunControl::Ready { .. } => Stage::Ready,
            GeneralLongRunControl::Free { .. } => Stage::Free,
            GeneralLongRunControl::Given { .. } => Stage::Given,
            GeneralLongRunControl::Fire { .. } => Stage::Fire,
            GeneralLongRunControl::Wait { .. } => Stage::Wait,
            GeneralLongRunControl::Tied { .. } => Stage::Tied,
            GeneralLongRunControl::Operation { .. } => Stage::Operation,
        };
        writer.begin_array()?;
        writer.string("delay-long-run")?;
        writer.string(stage.text())?;
        writer.bool(self.control.held())?;
        match self.control {
            GeneralLongRunControl::Ready { .. } => {}
            GeneralLongRunControl::Free { ready, .. } => self.reference(ready, writer)?,
            GeneralLongRunControl::Given { ready, given, .. } => {
                self.reference(ready, writer)?;
                self.given(given, writer)?;
            }
            GeneralLongRunControl::Fire {
                ready, given, tie, ..
            } => {
                self.reference(ready, writer)?;
                self.given(given, writer)?;
                self.due(tie, writer)?;
            }
            GeneralLongRunControl::Wait { fire, .. } => self.reference(fire, writer)?,
            GeneralLongRunControl::Tied {
                fire, remaining, ..
            } => {
                self.reference(fire, writer)?;
                self.due(remaining, writer)?;
            }
            GeneralLongRunControl::Operation {
                physical_pre,
                identity,
                ..
            } => {
                self.reference(physical_pre, writer)?;
                identity.encode_into(writer)?;
            }
        }
        writer.end_array()
    }
}

impl ControlEvents<'_> {
    fn reference<S: Sink + ?Sized>(
        &self,
        key: &ProbabilityProductKey,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        let length = base64::encoded_len(key.as_bytes().len(), false).ok_or(
            filament_canonical::Error::Allocation {
                requested: usize::MAX,
            },
        )?;
        let required = writer
            .produced()
            .saturating_add(u64::try_from(length).unwrap_or(u64::MAX))
            .saturating_add(3);
        if required > self.bytes {
            return Err(filament_canonical::Error::Limit(
                filament_canonical::LimitExceeded {
                    kind: filament_canonical::LimitKind::CanonicalBytes,
                    bound: self.bytes,
                    required,
                },
            ));
        }
        writer.reserve(length)?;
        let mut text = String::new();
        text.try_reserve_exact(length)
            .map_err(|_| filament_canonical::Error::Allocation { requested: length })?;
        URL_SAFE_NO_PAD.encode_string(key.as_bytes(), &mut text);
        writer.string(&text)
    }
    fn given<S: Sink + ?Sized>(
        &self,
        given: &[(Schedule, u64)],
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        writer.begin_array()?;
        for (schedule, delay) in given {
            writer.begin_array()?;
            schedule.encode_into(writer)?;
            decimal(*delay, writer)?;
            writer.end_array()?;
        }
        writer.end_array()
    }
    fn due<S: Sink + ?Sized>(
        &self,
        due: &[Schedule],
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        writer.begin_array()?;
        for schedule in due {
            schedule.encode_into(writer)?;
        }
        writer.end_array()
    }
}

pub(in crate::probability_certificate) fn decimal<S: Sink + ?Sized>(
    mut value: u64,
    writer: &mut Writer<'_, S>,
) -> Result<(), filament_canonical::Error> {
    let mut bytes = [b'0'; 20];
    let mut index = bytes.len();
    loop {
        index -= 1;
        bytes[index] = b'0'
            + u8::try_from(value % 10)
                .map_err(|_| filament_canonical::Error::Serialize("decimal digit".into()))?;
        value /= 10;
        if value == 0 {
            break;
        }
    }
    let text = std::str::from_utf8(&bytes[index..])
        .map_err(|_| filament_canonical::Error::Serialize("decimal digit".into()))?;
    writer.string(text)
}

// This matches the existing RegionKey encoder's transport-only allocation
// policy. Real document readers always supply their finite caller limits.
fn transport_limits() -> ProbabilityDocumentLimits {
    ProbabilityDocumentLimits {
        bytes: u64::MAX,
        storage_bytes: u64::MAX,
        states: usize::MAX,
        edges: usize::MAX,
        scalar_bits: u64::MAX,
        accounting: crate::AccountingLimits::default().0,
    }
}

/// Family identification does not establish a source or numerical premise.
pub(in crate::probability_certificate) fn owns(
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &crate::Cancel,
) -> Result<bool, ProbabilityDocumentError> {
    Ok(super::profile_dispatch(bytes, limits, cancel)? == super::ProfileDispatch::GeneralLongRun)
}

#[cfg(test)]
mod tests {
    use super::super::scheduler_choice::{read_scheduler_choice, write_scheduler_choice};
    use super::super::{activated_product_key, reset_product_key_with_budget};
    use super::*;
    use crate::probability_certificate::region_key::NativeRegionKey;
    use crate::{
        ActivationPhase, ClaimClock, ClockPlace, Corner, DigitalTail, ProductAction, RegionClock,
        RegionKey,
    };
    use filament_exact::{Cancel, ObjectId, ObjectReference};
    use ix_trace_rs::trace;
    use serde_json::json;

    fn limits() -> ProbabilityDocumentLimits {
        super::super::tests::limits()
    }

    fn reference() -> ObjectReference {
        ObjectReference::new(
            crate::fixture_universe(1),
            crate::fixture_effective(2),
            ObjectId::new("receiver").unwrap(),
        )
    }

    fn reference_json() -> Value {
        serde_json::from_str(
            &fsl_eval::simulation::model::reference_canonical_text(&reference()).unwrap(),
        )
        .unwrap()
    }

    fn identity(field: &str, slot: u64) -> Value {
        json!({"type":"clock_place", "object":reference_json(), "field":{"package":"fixture","node":field},
            "path":[{"type":"slot","index":slot.to_string()}]})
    }

    fn schedule(name: &str) -> Schedule {
        let value = json!([{"package":"fixture","node":name}, reference_json(), []]);
        Schedule::read_canonical(&super::super::canonical(&value, limits().bytes).unwrap()).unwrap()
    }

    fn boundary(control: &GeneralLongRunControl) -> RegionKey {
        RegionKey {
            binding: Some(reference_json()),
            discrete: serde_json::from_slice(super::super::tests::model_bytes(0)).unwrap(),
            unit: json!([
                "declared",
                fsl_foundation::node_wire::node_key_to_json(&crate::fixture_node(2)).unwrap()
            ]),
            scale: 1,
            clocks: Vec::new(),
            claim_clocks: Vec::new(),
            tail: DigitalTail::Running,
            monitor: Some(control.to_json().unwrap().into()),
            accumulator: None,
            pending: None,
            corner: Some(Corner {
                coordinates: Vec::new(),
                ticks_per_unit: 1,
            }),
        }
    }

    fn key(control: &GeneralLongRunControl) -> ProbabilityProductKey {
        boundary(control).encode().unwrap()
    }

    fn changed(
        key: &ProbabilityProductKey,
        edit: impl FnOnce(&mut Value),
    ) -> ProbabilityProductKey {
        let mut value: Value = serde_json::from_slice(key.as_bytes()).unwrap();
        edit(&mut value);
        ProbabilityProductKey::from_canonical_bytes(
            super::super::canonical(&value, limits().bytes).unwrap(),
        )
    }

    fn fire(ready: &ProbabilityProductKey) -> GeneralLongRunControl {
        GeneralLongRunControl::Fire {
            held: true,
            ready: ready.clone(),
            given: vec![(schedule("A"), 2), (schedule("B"), 3)],
            tie: vec![schedule("A"), schedule("B")],
        }
    }

    #[trace(
        "FR-196-AC-15",
        "FR-920-AC-11",
        "FSpec-FR-725-AC-14",
        "FSpec-FR-725-AC-15"
    )]
    #[test]
    fn native_each_reference_actions_and_general_roles_round_trip() {
        use super::super::{LongRunOptimization, LongRunPolicyChoice, LongRunPolicyRow};
        let cancel = Cancel::new();
        let origin = key(&GeneralLongRunControl::Ready { held: false });
        let mut phases = Vec::new();
        for phase in [ActivationPhase::Waiting, ActivationPhase::Active] {
            let activated = activated_product_key(
                &origin,
                &reference(),
                phase,
                crate::ProbabilityDocumentIoLimits::default(),
                &cancel,
            )
            .unwrap();
            let native: Value = serde_json::from_slice(activated.as_bytes()).unwrap();
            assert!(
                native[2].is_object(),
                "the actual native instance is a tagged reference object"
            );
            assert_eq!(native[2], reference_json());
            let action = ProductAction::PostState(activated.clone());
            let bytes = action.to_bytes().unwrap();
            assert_eq!(ProductAction::parse(&bytes).unwrap(), action);
            assert_eq!(
                ProductAction::parse(&bytes).unwrap().to_bytes().unwrap(),
                bytes
            );
            let choice = crate::ProbabilisticSchedulerChoice::Deterministic(action.clone());
            let body = write_scheduler_choice(&choice, limits(), &cancel).unwrap();
            let mut meter = limits().accounting_meter(&cancel);
            assert_eq!(
                read_scheduler_choice(&body, limits(), &cancel, (&mut meter, &mut 0)).unwrap(),
                choice
            );
            let mut document = envelope_document(
                LongRunOptimization::Minimum,
                ProbabilityLimitReading::Liminf,
            );
            document.certificate.components.clear();
            document.certificate.predicate_states.clear();
            document.certificate.values[0].state = activated.clone();
            document.ranking = vec![(activated.clone(), 1)];
            document.policy = vec![LongRunPolicyRow {
                state: activated.clone(),
                choice: LongRunPolicyChoice::Deterministic(action),
            }];
            let bytes =
                write_general_long_run_probability_certificate(&document, limits(), &cancel)
                    .unwrap();
            assert_eq!(
                read_general_long_run_probability_certificate(&bytes, limits(), &cancel).unwrap(),
                document
            );
            phases.push(activated);
        }
        let state = reset_root(&phases[0], 0, 2);
        let mut reset = envelope_document(
            LongRunOptimization::Minimum,
            ProbabilityLimitReading::Liminf,
        );
        reset.certificate.components.clear();
        reset.certificate.predicate_states.clear();
        reset.certificate.values[0].state = state.clone();
        reset.ranking = vec![(state.clone(), 1)];
        reset.policy = vec![LongRunPolicyRow {
            state,
            choice: LongRunPolicyChoice::Deterministic(ProductAction::PostState(phases[1].clone())),
        }];
        let bytes =
            write_general_long_run_reset_probability_certificate(&reset, 2, limits(), &cancel)
                .unwrap();
        assert_eq!(
            read_general_long_run_reset_probability_certificate(&bytes, 2, limits(), &cancel)
                .unwrap(),
            reset
        );
    }

    #[trace("FR-196-AC-15", "FR-920-AC-11", "FSpec-FR-725-AC-14")]
    #[test]
    fn native_each_action_refuses_malformed_reference_identities() {
        let activated = activated_product_key(
            &key(&GeneralLongRunControl::Ready { held: false }),
            &reference(),
            ActivationPhase::Waiting,
            crate::ProbabilityDocumentIoLimits::default(),
            &Cancel::new(),
        )
        .unwrap();
        for malformed in [
            changed(&activated, |value| value[2]["extra"] = json!(true)),
            changed(&activated, |value| {
                value[2].as_object_mut().unwrap().remove("identity");
            }),
            changed(&activated, |value| value[2]["identity"] = json!("")),
            changed(&activated, |value| value[2]["type"] = json!("other")),
            changed(&activated, |value| value[2]["universe"] = json!(7)),
            changed(&activated, |value| value[2]["object_type"] = json!(null)),
            changed(&activated, |value| {
                value[2]["object_type"]["extra"] = json!(true)
            }),
            changed(&activated, |value| value[3] = json!(null)),
        ] {
            let bytes = ProductAction::PostState(malformed).to_bytes().unwrap();
            assert!(matches!(
                ProductAction::parse(&bytes),
                Err(crate::ProductActionRefusal::Shape)
            ));
        }
    }

    #[trace("FR-921-AC-32", "FR-920-AC-11", "FR-196-AC-28", "FSpec-FR-725-AC-14")]
    #[test]
    fn all_seven_general_stages_round_trip_through_shared_keys_and_raw_post_states() {
        let ready_control = GeneralLongRunControl::Ready { held: true };
        let ready = key(&ready_control);
        let fire_control = fire(&ready);
        let mut physical = boundary(&fire_control);
        physical.claim_clocks = vec![ClaimClock::Commit {
            bound: 2,
            place: ClockPlace::Integer(0),
        }];
        physical.corner.as_mut().unwrap().coordinates = vec![0];
        let fire = physical.encode().unwrap();
        let operation_control = GeneralLongRunControl::Operation {
            held: true,
            physical_pre: ready.clone(),
            identity: Box::new(schedule("A")),
        };
        let mut operation = boundary(&operation_control);
        operation.pending = Some(json!([
            "drawn",
            serde_json::from_slice::<Value>(schedule("A").as_bytes()).unwrap(),
            []
        ]));
        let controls = [
            (ready_control, ready.clone()),
            {
                let c = GeneralLongRunControl::Free {
                    held: true,
                    ready: ready.clone(),
                };
                let k = key(&c);
                (c, k)
            },
            {
                let c = GeneralLongRunControl::Given {
                    held: true,
                    ready: ready.clone(),
                    given: vec![(schedule("A"), 0), (schedule("B"), 3)],
                };
                let k = key(&c);
                (c, k)
            },
            (fire_control, fire.clone()),
            {
                let c = GeneralLongRunControl::Wait {
                    held: true,
                    fire: fire.clone(),
                };
                let k = key(&c);
                (c, k)
            },
            {
                let c = GeneralLongRunControl::Tied {
                    held: true,
                    fire: fire.clone(),
                    remaining: vec![schedule("B")],
                };
                let k = key(&c);
                (c, k)
            },
            (operation_control, operation.encode().unwrap()),
        ];
        for (control, key) in controls {
            assert_eq!(
                GeneralLongRunControl::from_json(&control.to_json().unwrap(), limits()).unwrap(),
                control
            );
            assert_eq!(
                GeneralLongRunControl::from_key(&key, limits()).unwrap(),
                control
            );
            assert_eq!(
                GeneralLongRunControl::read_key(&URL_SAFE_NO_PAD.encode(key.as_bytes()), limits())
                    .unwrap(),
                key
            );
            let action = ProductAction::PostState(key.clone());
            let bytes = action.to_bytes().unwrap();
            assert_eq!(ProductAction::parse(&bytes).unwrap(), action);
            let raw: Value = serde_json::from_slice(&bytes).unwrap();
            assert!(
                raw[1].is_array(),
                "only PostState carries the raw complete key array"
            );
            let monitor = control.to_json().unwrap();
            if !matches!(control, GeneralLongRunControl::Ready { .. }) {
                assert!(
                    monitor[3].is_string(),
                    "monitor references use complete KeyText"
                );
            }
        }
        let wire: Value = serde_json::from_slice(fire.as_bytes()).unwrap();
        assert_eq!(wire[4][1][5], json!(["commit", "2", "0", "0"]));
    }

    #[trace("FR-921-AC-32", "FR-920-AC-11", "FSpec-FR-725-AC-14")]
    #[test]
    fn general_controls_refuse_unknown_stages_arities_reordered_sets_and_wrong_reference_roles() {
        let ready = key(&GeneralLongRunControl::Ready { held: true });
        let fire_key = key(&fire(&ready));
        let valid = GeneralLongRunControl::Given {
            held: true,
            ready: ready.clone(),
            given: vec![(schedule("A"), 0), (schedule("B"), 3)],
        }
        .to_json()
        .unwrap();
        let mut malformed = Vec::new();
        let mut value = valid.clone();
        value[1] = json!("region-unknown");
        malformed.push(value);
        let mut value = valid.clone();
        value.as_array_mut().unwrap().push(Value::Null);
        malformed.push(value);
        let mut value = valid.clone();
        value.as_array_mut().unwrap().pop();
        malformed.push(value);
        let mut value = valid.clone();
        value[4].as_array_mut().unwrap().reverse();
        malformed.push(value);
        let mut value = valid.clone();
        value[4][1] = value[4][0].clone();
        malformed.push(value);
        let mut value = valid.clone();
        value[4][0][1] = json!("01");
        malformed.push(value);
        let mut value = valid.clone();
        value[3] = serde_json::from_slice(ready.as_bytes()).unwrap();
        malformed.push(value);
        let mut value = valid.clone();
        value[3] = json!(URL_SAFE_NO_PAD.encode(fire_key.as_bytes()));
        malformed.push(value);
        let mut value = fire(&ready).to_json().unwrap();
        value[5] = json!([]);
        malformed.push(value);
        let mut value = fire(&ready).to_json().unwrap();
        value[5].as_array_mut().unwrap().reverse();
        malformed.push(value);
        let mut value = fire(&ready).to_json().unwrap();
        value[5][1] = value[5][0].clone();
        malformed.push(value);
        let mut value = GeneralLongRunControl::Wait {
            held: true,
            fire: fire_key,
        }
        .to_json()
        .unwrap();
        value[3] = json!(URL_SAFE_NO_PAD.encode(ready.as_bytes()));
        malformed.push(value);
        for value in malformed {
            assert!(
                GeneralLongRunControl::from_json(&value, limits()).is_err(),
                "malformed monitor admitted: {value}"
            );
        }
        let mut reversed = fire(&ready);
        if let GeneralLongRunControl::Fire { tie, .. } = &mut reversed {
            tie.reverse();
        }
        assert!(
            reversed.to_json().is_err(),
            "the typed writer enforces the same canonical sets"
        );
    }

    #[trace("FR-921-AC-32", "FR-920-AC-11", "FR-196-AC-28", "FSpec-FR-725-AC-14")]
    #[test]
    fn general_activation_and_pending_draw_use_the_original_native_slots() {
        let origin = key(&GeneralLongRunControl::Ready { held: false });
        for phase in [ActivationPhase::Waiting, ActivationPhase::Active] {
            let activated = activated_product_key(
                &origin,
                &reference(),
                phase,
                crate::ProbabilityDocumentIoLimits::default(),
                &Cancel::new(),
            )
            .unwrap();
            let wire: Value = serde_json::from_slice(activated.as_bytes()).unwrap();
            assert_eq!(wire[1], reference_json());
            assert_eq!(wire[2], reference_json());
            assert_eq!(
                wire[3],
                json!(match phase {
                    ActivationPhase::Waiting => "waiting",
                    ActivationPhase::Active => "active",
                })
            );
            assert_eq!(wire.as_array().unwrap().len(), 8);
            assert_eq!(
                GeneralLongRunControl::from_key(&activated, limits()).unwrap(),
                GeneralLongRunControl::Ready { held: false }
            );
        }
        let waiting = activated_product_key(
            &origin,
            &reference(),
            ActivationPhase::Waiting,
            crate::ProbabilityDocumentIoLimits::default(),
            &Cancel::new(),
        )
        .unwrap();
        assert!(GeneralLongRunControl::from_key(
            &changed(&waiting, |value| value[5][2] = json!(true)),
            limits()
        )
        .is_err());
        let control = GeneralLongRunControl::Operation {
            held: false,
            physical_pre: origin.clone(),
            identity: Box::new(schedule("A")),
        };
        let mut pending = boundary(&control);
        assert!(
            pending.encode().is_err(),
            "operation-pending retains even an empty public draw"
        );
        pending.pending = Some(json!([
            "drawn",
            serde_json::from_slice::<Value>(schedule("A").as_bytes()).unwrap(),
            []
        ]));
        let key = pending.encode().unwrap();
        assert_eq!(
            GeneralLongRunControl::from_key(&key, limits()).unwrap(),
            control
        );
        for malformed in [
            changed(&key, |value| {
                value[7][1] = serde_json::from_slice(schedule("B").as_bytes()).unwrap()
            }),
            changed(&key, |value| value[7][2] = Value::Null),
            changed(&key, |value| {
                value[7].as_array_mut().unwrap().push(Value::Null)
            }),
            changed(&key, |value| {
                value.as_array_mut().unwrap().push(Value::Null)
            }),
            changed(&key, |value| value[3] = json!("active")),
        ] {
            assert!(GeneralLongRunControl::from_key(&malformed, limits()).is_err());
        }
        let model_only = serde_json::from_slice::<Value>(origin.as_bytes()).unwrap()[4].clone();
        assert!(GeneralLongRunControl::read_key(
            &URL_SAFE_NO_PAD.encode(super::super::canonical(&model_only, limits().bytes).unwrap()),
            limits()
        )
        .is_err());
        assert!(
            super::super::decode_key(&URL_SAFE_NO_PAD.encode(origin.as_bytes()), limits()).is_err(),
            "ordinary family does not implicitly admit General"
        );
    }

    #[trace("FR-921-AC-32", "FR-920-AC-11", "FR-920-AC-2", "FSpec-FR-725-AC-14")]
    #[test]
    fn general_commit_has_joint_fraction_ranks_and_the_last_sorted_corner_coordinate() {
        let mut source = boundary(&GeneralLongRunControl::Ready { held: true });
        source.clocks = vec![
            RegionClock {
                identity: identity("z", 1),
                cap: 4,
                place: ClockPlace::Open {
                    integer: 1,
                    class: 2,
                },
            },
            RegionClock {
                identity: identity("a", 0),
                cap: 4,
                place: ClockPlace::Integer(0),
            },
        ];
        source.claim_clocks = vec![ClaimClock::Commit {
            bound: 2,
            place: ClockPlace::Open {
                integer: 0,
                class: 1,
            },
        }];
        source.corner.as_mut().unwrap().coordinates = vec![2, 0, 1];
        let key = source.encode().unwrap();
        let wire: Value = serde_json::from_slice(key.as_bytes()).unwrap();
        assert_eq!(wire[4][1][4][0][0], identity("a", 0));
        assert_eq!(wire[4][1][4][1][0], identity("z", 1));
        assert_eq!(wire[4][1][5], json!(["commit", "2", "0", "1"]));
        assert_eq!(wire[4][1][7], json!(["0", "2", "1"]));
        assert!(GeneralLongRunControl::from_key(&key, limits()).is_ok());
        for role in ["deadline", "elapsed"] {
            assert!(GeneralLongRunControl::from_key(
                &changed(&key, |value| value[4][1][5][0] = json!(role)),
                limits()
            )
            .is_err());
        }
        for malformed in [
            changed(&key, |value| {
                value[4][1][4][0][0] = json!(["Type", "clock", reference_json()])
            }),
            changed(&key, |value| {
                value[4][1][4][0][0]["field"] = json!("synthetic")
            }),
            changed(&key, |value| value[4][1][4][0][0]["extra"] = Value::Null),
            changed(&key, |value| value[4][1][5][3] = json!("3")),
            changed(&key, |value| value[4][1][5][2] = json!("4")),
            changed(&key, |value| {
                value[4][1][7].as_array_mut().unwrap().pop();
            }),
        ] {
            assert!(GeneralLongRunControl::from_key(&malformed, limits()).is_err());
        }
        source.claim_clocks = vec![ClaimClock::Deadline {
            limit: 2,
            place: ClockPlace::Integer(0),
        }];
        assert!(source.encode().is_err());
        source.clocks.clear();
        source.claim_clocks = vec![ClaimClock::Commit {
            bound: 0,
            place: ClockPlace::Saturated,
        }];
        source.corner.as_mut().unwrap().coordinates = vec![1];
        let all_free = source.encode().unwrap();
        assert_eq!(
            serde_json::from_slice::<Value>(all_free.as_bytes()).unwrap()[4][1][5],
            json!(["commit", "0", "1", "0"])
        );
        source.claim_clocks = vec![ClaimClock::Commit {
            bound: u64::MAX,
            place: ClockPlace::Integer(0),
        }];
        assert!(source.encode().is_err());
    }

    fn envelope_document(
        optimization: super::super::LongRunOptimization,
        reading: ProbabilityLimitReading,
    ) -> GeneralLongRunDocument {
        use super::super::{
            ExactProbabilityValue, LongRunPolicyChoice, LongRunPolicyRow,
            LongRunProbabilityComponent, LongRunProbabilityDocument,
        };
        let state = key(&GeneralLongRunControl::Ready { held: true });
        GeneralLongRunDocument {
            certificate: LongRunProbabilityDocument {
                identity: super::super::ObligationIdentity::new(crate::fixture_node(1), None, 0),
                optimization,
                fairness: Vec::new(),
                predicate_states: vec![state.clone()],
                values: vec![ExactProbabilityValue {
                    state: state.clone(),
                    value: filament_exact::Rational::new(1_i64.into(), 1_i64.into()).unwrap(),
                }],
                components: vec![LongRunProbabilityComponent {
                    value: filament_exact::Rational::new(1_i64.into(), 1_i64.into()).unwrap(),
                    gain: filament_exact::Rational::new(1_i64.into(), 1_i64.into()).unwrap(),
                    bias: vec![ExactProbabilityValue {
                        state: state.clone(),
                        value: filament_exact::Rational::new(0_i64.into(), 1_i64.into()).unwrap(),
                    }],
                    policy: Some(vec![LongRunPolicyRow {
                        state,
                        choice: LongRunPolicyChoice::Deterministic(ProductAction::TerminalStutter),
                    }]),
                }],
            },
            unit: crate::fixture_node(2),
            scale: 2,
            reading,
            ranking: Vec::new(),
            policy: Vec::new(),
            conditional: None,
        }
    }

    fn reset_root(key: &ProbabilityProductKey, root: u32, roots: usize) -> ProbabilityProductKey {
        let limits = limits();
        let cancel = Cancel::new();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 0;
        let mut admission = crate::ProbabilityKeyAdmission::new(
            &mut meter,
            &mut storage,
            limits.storage_bytes,
            &cancel,
        );
        reset_product_key_with_budget(
            key,
            root,
            roots,
            filament_semantic_value::identity_limits::IdentityLimits {
                input_bytes: limits.bytes,
            },
            &mut admission,
            &cancel,
        )
        .unwrap()
    }

    #[trace(
        "FR-196-AC-18",
        "FSpec-FR-412-AC-35",
        "FSpec-FR-412-AC-40",
        "FSpec-FR-412-AC-41",
        "FSpec-FR-725-AC-15"
    )]
    #[test]
    fn general_reset_role_keeps_root_identity_and_refuses_source_role_confusion() {
        use super::super::{LongRunOptimization, LongRunPolicyChoice, LongRunPolicyRow};
        let cancel = Cancel::new();
        let original = activated_product_key(
            &key(&GeneralLongRunControl::Ready { held: false }),
            &reference(),
            ActivationPhase::Waiting,
            crate::ProbabilityDocumentIoLimits::default(),
            &cancel,
        )
        .unwrap();
        assert_eq!(reset_root(&original, 0, 1), original);
        let first = reset_root(&original, 0, 2);
        let second = reset_root(&original, 1, 2);
        assert_ne!(first, second);
        let first_wire: Value = serde_json::from_slice(first.as_bytes()).unwrap();
        assert_eq!(first_wire[8], json!(0));
        assert!(GeneralLongRunControl::from_key(&first, limits()).is_err());
        let post = format!(
            "[\"post-state\",{}]",
            std::str::from_utf8(first.as_bytes()).unwrap()
        );
        assert!(ProductAction::parse(post.as_bytes()).is_err());
        assert!(ProductAction::parse(br#"{"type":"reset"}"#).is_err());
        let mut document = envelope_document(
            LongRunOptimization::Minimum,
            ProbabilityLimitReading::Liminf,
        );
        document.certificate.components.clear();
        document.certificate.predicate_states.clear();
        document.certificate.values[0].state = first.clone();
        document.ranking = vec![(first.clone(), 1)];
        document.policy = vec![LongRunPolicyRow {
            state: first,
            choice: LongRunPolicyChoice::Deterministic(ProductAction::Reset),
        }];
        let bytes =
            write_general_long_run_reset_probability_certificate(&document, 2, limits(), &cancel)
                .unwrap();
        assert_eq!(
            read_general_long_run_reset_probability_certificate(&bytes, 2, limits(), &cancel)
                .unwrap(),
            document
        );
        let wire: Value = serde_json::from_slice(&bytes).unwrap();
        assert_eq!(wire["kind"], "exact");
        assert_eq!(wire["policy"][0]["choice"], json!({"type":"reset"}));
        for member in ["components", "realization", "conditional"] {
            assert!(wire.get(member).is_none());
        }
        assert!(read_general_long_run_probability_certificate(&bytes, limits(), &cancel).is_err());
        for kind in ["long-run", "conditional"] {
            let mut wrong_role = wire.clone();
            wrong_role["kind"] = json!(kind);
            let wrong_role = super::super::canonical(&wrong_role, limits().bytes).unwrap();
            assert!(matches!(
                read_general_long_run_reset_probability_certificate(
                    &wrong_role,
                    2,
                    limits(),
                    &cancel
                ),
                Err(ProbabilityDocumentError::MalformedMember("kind"))
            ));
        }
        assert!(
            write_general_long_run_probability_certificate(&document, limits(), &cancel).is_err()
        );
        assert!(matches!(
            read_general_long_run_reset_probability_certificate(&bytes, 1, limits(), &cancel),
            Err(ProbabilityDocumentError::MalformedMember("values"))
        ));
        for member in ["values", "policy", "ranking"] {
            let mut malformed = wire.clone();
            malformed[member][0]["state"] = json!(URL_SAFE_NO_PAD.encode(original.as_bytes()));
            let malformed = super::super::canonical(&malformed, limits().bytes).unwrap();
            assert!(
                matches!(read_general_long_run_reset_probability_certificate(&malformed, 2, limits(), &cancel),
                Err(ProbabilityDocumentError::MalformedMember(at)) if at == member)
            );
        }
        let mut extra = wire.clone();
        extra["components"] = json!([]);
        assert!(matches!(
            read_general_long_run_reset_probability_certificate(
                &super::super::canonical(&extra, limits().bytes).unwrap(),
                2,
                limits(),
                &cancel
            ),
            Err(ProbabilityDocumentError::MalformedMember("components"))
        ));
    }

    #[trace("FR-920-AC-12", "FR-921-AC-33", "FSpec-FR-725-AC-15")]
    #[test]
    fn general_reset_non_reset_choices_retain_post_state_and_ordinary_support() {
        use super::super::{LongRunOptimization, LongRunPolicyChoice, LongRunPolicyRow};
        let cancel = Cancel::new();
        let original = activated_product_key(
            &key(&GeneralLongRunControl::Ready { held: false }),
            &reference(),
            ActivationPhase::Waiting,
            crate::ProbabilityDocumentIoLimits::default(),
            &cancel,
        )
        .unwrap();
        for action in [
            ProductAction::PostState(original.clone()),
            ProductAction::UnitDelay,
            ProductAction::IdleDelay,
            ProductAction::TerminalStutter,
        ] {
            let mut document = envelope_document(
                LongRunOptimization::Minimum,
                ProbabilityLimitReading::Liminf,
            );
            document.certificate.components.clear();
            document.certificate.predicate_states.clear();
            document.certificate.values[0].state = original.clone();
            document.ranking = vec![(original.clone(), 1)];
            document.policy = vec![LongRunPolicyRow {
                state: original.clone(),
                choice: LongRunPolicyChoice::Deterministic(action),
            }];
            let bytes = write_general_long_run_reset_probability_certificate(
                &document,
                1,
                limits(),
                &cancel,
            )
            .unwrap();
            assert_eq!(
                read_general_long_run_reset_probability_certificate(&bytes, 1, limits(), &cancel)
                    .unwrap(),
                document
            );
        }
    }

    #[trace("FR-920-AC-12", "FSpec-FR-725-AC-13")]
    #[test]
    fn general_envelope_round_trips_all_five_optimizations_and_directional_readings() {
        use super::super::LongRunOptimization;
        let cancel = Cancel::new();
        for (optimization, reading, label) in [
            (
                LongRunOptimization::Minimum,
                ProbabilityLimitReading::Liminf,
                "minimum",
            ),
            (
                LongRunOptimization::Maximum,
                ProbabilityLimitReading::Limsup,
                "maximum",
            ),
            (
                LongRunOptimization::Workload,
                ProbabilityLimitReading::Liminf,
                "workload",
            ),
            (
                LongRunOptimization::Workload,
                ProbabilityLimitReading::Limsup,
                "workload",
            ),
            (
                LongRunOptimization::WorkloadMinimum,
                ProbabilityLimitReading::Liminf,
                "workload-minimum",
            ),
            (
                LongRunOptimization::WorkloadMaximum,
                ProbabilityLimitReading::Limsup,
                "workload-maximum",
            ),
        ] {
            let expected = envelope_document(optimization, reading);
            let bytes =
                write_general_long_run_probability_certificate(&expected, limits(), &cancel)
                    .unwrap();
            assert_eq!(
                read_general_long_run_probability_certificate(&bytes, limits(), &cancel).unwrap(),
                expected
            );
            let wire: Value = serde_json::from_slice(&bytes).unwrap();
            assert_eq!(wire["objective"]["optimization"], label);
            assert_eq!(
                wire["objective"]["timed"]["projection"],
                "region-corner-envelope/v1"
            );
            assert_eq!(wire["realization"], json!({"kind":"corner-limit/v1"}));
            super::super::tests::assert_backend_provider_schema(&bytes);
        }
    }

    #[trace("FR-920-AC-12", "FSpec-FR-725-AC-15")]
    #[test]
    fn general_conditional_codec_preserves_roles_and_forbids_outer_component_recipes() {
        use super::super::{LongRunOptimization, ProbabilityConditional};
        let cancel = Cancel::new();
        let part = write_general_long_run_probability_certificate(
            &envelope_document(
                LongRunOptimization::Maximum,
                ProbabilityLimitReading::Limsup,
            ),
            limits(),
            &cancel,
        )
        .unwrap();
        for conditional in [
            ProbabilityConditional::Ratio {
                numerator: part.clone(),
                denominator: part.clone(),
            },
            ProbabilityConditional::Optimum {
                post: part.clone(),
                reset: part.clone(),
            },
            ProbabilityConditional::Vacuous,
        ] {
            let mut expected = envelope_document(
                LongRunOptimization::Maximum,
                ProbabilityLimitReading::Limsup,
            );
            expected.certificate.components.clear();
            if matches!(conditional, ProbabilityConditional::Vacuous) {
                expected.certificate.values.clear();
            }
            expected.conditional = Some(conditional);
            let bytes =
                write_general_long_run_probability_certificate(&expected, limits(), &cancel)
                    .unwrap();
            assert_eq!(
                read_general_long_run_probability_certificate(&bytes, limits(), &cancel).unwrap(),
                expected
            );
            let wire: Value = serde_json::from_slice(&bytes).unwrap();
            assert_eq!(wire["kind"], "conditional");
            for member in ["components", "ranking", "policy", "realization"] {
                assert!(
                    wire.get(member).is_none(),
                    "outer conditional contains {member}"
                );
                let mut altered = wire.clone();
                altered[member] = if member == "realization" {
                    json!({"kind":"corner-limit/v1"})
                } else {
                    json!([])
                };
                assert!(read_general_long_run_probability_certificate(
                    &super::super::canonical(&altered, limits().bytes).unwrap(),
                    limits(),
                    &cancel
                )
                .is_err());
                altered[member] = Value::Null;
                let bytes = super::super::canonical(&altered, limits().bytes).unwrap();
                let mut meter = limits().accounting_meter(&cancel);
                assert!(
                    identity_with_budget(&bytes, limits(), &cancel, &mut meter, &mut 0).is_err(),
                    "a forbidden null {member} is still a present outer member"
                );
            }
            super::super::tests::assert_backend_provider_schema(&bytes);
            expected.certificate.components = envelope_document(
                LongRunOptimization::Maximum,
                ProbabilityLimitReading::Limsup,
            )
            .certificate
            .components;
            assert!(
                write_general_long_run_probability_certificate(&expected, limits(), &cancel)
                    .is_err()
            );
        }
    }

    #[trace("FR-920-AC-12", "FR-921-AC-33", "FSpec-FR-725-AC-13")]
    #[test]
    fn general_envelope_rejects_mixed_recipes_wrong_direction_and_policy_aliases() {
        use super::super::LongRunOptimization;
        let cancel = Cancel::new();
        let bytes = write_general_long_run_probability_certificate(
            &envelope_document(
                LongRunOptimization::Maximum,
                ProbabilityLimitReading::Limsup,
            ),
            limits(),
            &cancel,
        )
        .unwrap();
        let original: Value = serde_json::from_slice(&bytes).unwrap();
        let edits: &[fn(&mut Value)] = &[
            |wire| wire["objective"]["timed"]["reading"] = json!("liminf"),
            |wire| wire["objective"]["timed"]["projection"] = json!("reset-position/v1"),
            |wire| wire["objective"]["timed"]["projection"] = json!("unknown"),
            |wire| {
                wire["objective"]["timed"]
                    .as_object_mut()
                    .unwrap()
                    .remove("projection");
            },
            |wire| wire["realization"] = json!({"kind":"fixed/v1"}),
            |wire| wire["realization"]["epsilon"] = json!("1/10"),
            |wire| wire["counter"] = json!(0),
            |wire| wire["clock_mask"] = json!([]),
            |wire| wire["components"][0]["policy"] = json!([]),
            |wire| {
                wire["components"][0]
                    .as_object_mut()
                    .unwrap()
                    .remove("policy");
            },
            |wire| wire["components"][0]["policy"][0]["choice"] = json!(["free-delays", []]),
            |wire| {
                wire["objective"]["fairness"] =
                    json!([{"kind":"strong","operation":"A","granularity":"whole"}])
            },
        ];
        for edit in edits {
            let mut wire = original.clone();
            edit(&mut wire);
            let bytes = super::super::canonical(&wire, limits().bytes).unwrap();
            assert!(
                read_general_long_run_probability_certificate(&bytes, limits(), &cancel).is_err(),
                "admitted malformed envelope {wire}"
            );
        }
    }

    #[trace("FR-920-AC-12", "FR-921-AC-33", "FSpec-FR-725-AC-13")]
    #[test]
    fn general_decoder_preserves_the_callers_consumed_work_and_storage() {
        use super::super::LongRunOptimization;
        let cancel = Cancel::new();
        let bytes = write_general_long_run_probability_certificate(
            &envelope_document(
                LongRunOptimization::Maximum,
                ProbabilityLimitReading::Limsup,
            ),
            limits(),
            &cancel,
        )
        .unwrap();
        let mut limits = limits();
        limits.accounting.work_units = 5;
        let scope = filament_exact::WorkScope::new(limits.accounting);
        let mut meter = scope.meter();
        meter
            .charge(
                filament_exact::Charge::new(filament_exact::ChargePoint::GraphEdge)
                    .work(filament_exact::Integer::from(4_u64)),
            )
            .unwrap();
        let mut storage = 17;
        assert!(matches!(
            read_with_budget(&bytes, limits, &cancel, &mut meter, &mut storage),
            Err(ProbabilityDocumentError::Accounting(_))
        ));
        assert_eq!(scope.consumed_work(), 4);
        assert_eq!(storage, 17);
        let mut meter = self::limits().accounting_meter(&cancel);
        let mut storage = self::limits().storage_bytes;
        assert!(matches!(
            read_with_budget(&bytes, self::limits(), &cancel, &mut meter, &mut storage),
            Err(ProbabilityDocumentError::Limit {
                limit: super::super::ProbabilityDocumentLimit::StorageBytes,
                ..
            })
        ));
    }

    #[trace("FR-921-AC-33", "FR-920-AC-12", "FSpec-FR-725-AC-15")]
    #[test]
    fn general_identity_header_leaves_objective_and_numerical_rows_for_original_instancing() {
        use super::super::LongRunOptimization;
        let cancel = Cancel::new();
        let expected = envelope_document(
            LongRunOptimization::Maximum,
            ProbabilityLimitReading::Limsup,
        );
        let bytes =
            write_general_long_run_probability_certificate(&expected, limits(), &cancel).unwrap();
        let wire: Value = serde_json::from_slice(&bytes).unwrap();
        for edit in [
            (|wire: &mut Value| wire["values"][0]["value"] = json!({"not-a-rational":true}))
                as fn(&mut Value),
            |wire: &mut Value| wire["objective"] = json!(false),
        ] {
            let mut altered = wire.clone();
            edit(&mut altered);
            let bytes = super::super::canonical(&altered, limits().bytes).unwrap();
            let mut meter = limits().accounting_meter(&cancel);
            let mut storage = 0;
            assert_eq!(
                identity_with_budget(&bytes, limits(), &cancel, &mut meter, &mut storage).unwrap(),
                expected.certificate.identity
            );
            assert!(
                read_general_long_run_probability_certificate(&bytes, limits(), &cancel).is_err()
            );
        }
        let mut altered = wire;
        altered["invented_member"] = json!([]);
        let bytes = super::super::canonical(&altered, limits().bytes).unwrap();
        let mut meter = limits().accounting_meter(&cancel);
        assert!(identity_with_budget(&bytes, limits(), &cancel, &mut meter, &mut 0).is_err());
    }
    #[trace("FR-196-AC-15", "FR-920-AC-12", "FR-921-AC-33", "FSpec-FR-725-AC-15")]
    #[test]
    fn general_activation_exact_role_uses_native_keys_and_preserves_ordinary_codec_boundary() {
        use super::super::{
            ExactProbabilityValue, ProbabilityCertificateDocument, ProbabilityObjective,
            TimedProbabilityForm, TimedProbabilityObjective, TimedProbabilityRoute,
        };
        let cancel = Cancel::new();
        let origin = key(&GeneralLongRunControl::Ready { held: false });
        let waiting = activated_product_key(
            &origin,
            &reference(),
            ActivationPhase::Waiting,
            crate::ProbabilityDocumentIoLimits::default(),
            &cancel,
        )
        .unwrap();
        let active = activated_product_key(
            &origin,
            &reference(),
            ActivationPhase::Active,
            crate::ProbabilityDocumentIoLimits::default(),
            &cancel,
        )
        .unwrap();
        let mut keys = vec![waiting, active.clone()];
        keys.sort();
        let mut expected: ProbabilityCertificateDocument = super::super::tests::document();
        expected.cyclic_dtmc = true;
        expected.optimization = ProbabilityObjective::Workload;
        expected.timed = Some(TimedProbabilityObjective {
            route: TimedProbabilityRoute::Region,
            unit: crate::fixture_node(2),
            scale: 1,
            form: TimedProbabilityForm::Reach,
            chain: None,
        });
        expected.targets = vec![active];
        expected.values = keys
            .iter()
            .map(|state| ExactProbabilityValue {
                state: state.clone(),
                value: filament_exact::Rational::from_integer(1_u64.into()),
            })
            .collect();
        expected.ranking = keys.iter().map(|state| (state.clone(), 0)).collect();
        let bytes = super::super::write_general_activation_probability_certificate(
            &expected,
            limits(),
            &cancel,
        )
        .unwrap();
        assert_eq!(
            super::super::read_general_activation_probability_certificate(
                &bytes,
                limits(),
                &cancel
            )
            .unwrap(),
            expected
        );
        for infinity in [true, false] {
            let mut wire: Value = serde_json::from_slice(&bytes).unwrap();
            if infinity {
                wire["values"][0]["value"] = json!({"positive_infinity": true});
            } else {
                wire["values"].as_array_mut().unwrap().reverse();
            }
            let changed = super::super::canonical(&wire, limits().bytes).unwrap();
            assert!(
                matches!(
                    super::super::read_general_activation_probability_certificate(
                        &changed,
                        limits(),
                        &cancel
                    ),
                    Err(ProbabilityDocumentError::MalformedMember("values"))
                ),
                "activation probabilities remain finite and canonically ordered"
            );
        }
        let mut meter = limits().accounting_meter(&cancel);
        let mut storage = limits().storage_bytes;
        assert!(
            matches!(
                super::super::read_general_activation_with_budget(
                    &bytes,
                    limits(),
                    &cancel,
                    &mut meter,
                    &mut storage
                ),
                Err(ProbabilityDocumentError::Limit {
                    limit: super::super::ProbabilityDocumentLimit::StorageBytes,
                    ..
                })
            ),
            "the activation role retains the original spent storage prefix"
        );
        assert_eq!(storage, limits().storage_bytes);
        assert!(
            super::super::read_probability_certificate(&bytes, limits(), &cancel).is_err(),
            "ordinary exact admission remains closed to General/Each keys"
        );
        for member in ["policy", "reward", "event"] {
            let mut wire: Value = serde_json::from_slice(&bytes).unwrap();
            if member == "policy" {
                wire[member] = json!([]);
            } else {
                wire["objective"][member] = json!(if member == "event" {
                    "always"
                } else {
                    "forged"
                });
            }
            let changed = super::super::canonical(&wire, limits().bytes).unwrap();
            assert!(
                super::super::read_general_activation_probability_certificate(
                    &changed,
                    limits(),
                    &cancel
                )
                .is_err(),
                "unexpected {member} widens activation role"
            );
        }
        let mut forged = expected.clone();
        forged.optimization = ProbabilityObjective::WorkloadMinimum;
        assert!(
            super::super::write_general_activation_probability_certificate(
                &forged,
                limits(),
                &cancel
            )
            .is_err()
        );
        let mut forged = expected.clone();
        forged.cyclic_dtmc = false;
        assert!(
            super::super::write_general_activation_probability_certificate(
                &forged,
                limits(),
                &cancel
            )
            .is_err()
        );
        let mut wire: Value = serde_json::from_slice(&bytes).unwrap();
        wire["kind"] = json!("upper");
        assert!(
            super::super::read_general_activation_probability_certificate(
                &super::super::canonical(&wire, limits().bytes).unwrap(),
                limits(),
                &cancel
            )
            .is_err()
        );
        let mut forged = expected;
        forged.values[0].state = changed(&forged.values[0].state, |key| {
            key.as_array_mut().unwrap().push(json!(0))
        });
        assert!(
            super::super::write_general_activation_probability_certificate(
                &forged,
                limits(),
                &cancel
            )
            .is_err(),
            "ninth slots belong only to reset roots"
        );
    }
}
