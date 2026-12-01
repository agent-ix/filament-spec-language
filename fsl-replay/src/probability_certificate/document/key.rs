// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-196 embeds the parsed model and monitor keys, not their transports.

use super::*;
use ix_trace_rs::implements;
use quire_canonical::{Encode, Node, NodeRef, Sink, Writer};
use std::cell::RefCell;

pub(crate) fn model_product_key(
    binding: Option<&ObjectReference>,
    model_bytes: &[u8],
    monitor: Option<&fsl_eval::automaton::AutomatonStateKey>,
    limits: ProbabilityDocumentIoLimits,
    cancel: &Cancel,
) -> Result<ProbabilityProductKey, ProbabilityDocumentError> {
    model_product_key_with_storage(binding, model_bytes, monitor, limits, cancel, &mut 0)
}

pub(crate) fn model_product_key_with_storage(
    binding: Option<&ObjectReference>,
    model_bytes: &[u8],
    monitor: Option<&fsl_eval::automaton::AutomatonStateKey>,
    limits: ProbabilityDocumentIoLimits,
    cancel: &Cancel,
    storage: &mut u64,
) -> Result<ProbabilityProductKey, ProbabilityDocumentError> {
    poll(cancel)?;
    let admission = RefCell::new(writer::Admission::with_used(
        limits.storage_bytes,
        cancel,
        *storage,
    ));
    let result = encode_product(binding, model_bytes, monitor, limits, cancel, &admission);
    *storage = admission.borrow().used();
    result
}

fn encode_product(
    binding: Option<&ObjectReference>,
    model_bytes: &[u8],
    monitor: Option<&fsl_eval::automaton::AutomatonStateKey>,
    limits: ProbabilityDocumentIoLimits,
    cancel: &Cancel,
    admission: &RefCell<writer::Admission<'_>>,
) -> Result<ProbabilityProductKey, ProbabilityDocumentError> {
    let model = read(model_bytes, limits.bytes, admission)?;
    if !model_form(model.root()) {
        return Err(ProbabilityDocumentError::Malformed);
    }
    let monitor = monitor
        .map(|key| read(key.as_bytes(), limits.bytes, admission))
        .transpose()?;
    if monitor
        .as_ref()
        .is_some_and(|key| !automaton_key(key.root()))
    {
        return Err(ProbabilityDocumentError::Malformed);
    }
    let product = Product {
        binding,
        model: model.root(),
        monitor: monitor.as_ref().map(|key| key.root()),
    };
    let bytes = writer::encode_reserved(&product, limits.bytes, admission)?;
    poll(cancel)?;
    Ok(ProbabilityProductKey::from_canonical_bytes(bytes))
}

struct Product<'a> {
    binding: Option<&'a ObjectReference>,
    model: NodeRef<'a>,
    monitor: Option<NodeRef<'a>>,
}
impl Encode for Product<'_> {
    fn encode_into<S: Sink + ?Sized>(
        &self,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), quire_canonical::Error> {
        writer.begin_array()?;
        writer.string("filament.probability-product-key/v1")?;
        match self.binding {
            Some(binding) => fsl_eval::simulation::model::encode_reference(binding, writer)?,
            None => writer.null()?,
        }
        // The `on each` instance and its activation phase: null for the
        // `on origin` claims these profiles admit.
        writer.null()?;
        writer.null()?;
        writer.begin_array()?;
        writer.string("filament.simulation.state-key/v1")?;
        self.model.encode_into(writer)?;
        writer.end_array()?;
        match self.monitor {
            Some(monitor) => {
                writer.begin_array()?;
                writer.string("formula")?;
                monitor.encode_into(writer)?;
                writer.end_array()?;
            }
            None => writer.null()?,
        }
        writer.null()?;
        writer.null()?;
        writer.end_array()
    }
}

/// Full FR-196 key construction under the raw identity policy and actual caller.
pub(crate) fn model_product_key_with_budget(
    binding: Option<&ObjectReference>,
    model_bytes: &[u8],
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    budget: &mut dyn fsl_eval::simulation::model::ModelKeyBudget,
    cancel: &Cancel,
) -> Result<ProbabilityProductKey, fsl_eval::simulation::model::ModelKeyError> {
    formula_product_key_with_budget(binding, model_bytes, None, identity, budget, cancel)
}

pub(crate) fn formula_product_key_with_budget(
    binding: Option<&ObjectReference>,
    model_bytes: &[u8],
    monitor: Option<&fsl_eval::automaton::AutomatonStateKey>,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    budget: &mut dyn fsl_eval::simulation::model::ModelKeyBudget,
    cancel: &Cancel,
) -> Result<ProbabilityProductKey, fsl_eval::simulation::model::ModelKeyError> {
    use fsl_eval::simulation::model::ModelKeyError;
    use fsl_eval::simulation::EncodingRefusal;
    use quire_canonical::{Reservation, ReservationDenied};
    struct Reserve<'a>(&'a mut dyn fsl_eval::simulation::model::ModelKeyBudget);
    impl Reservation for Reserve<'_> {
        fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
            self.0.reserve(bytes).map_err(|_| ReservationDenied)
        }
    }
    let poll = || {
        cancel.poll();
        match cancel.tripped() {
            Some(cause) => Err(ModelKeyError::Cancelled(cause)),
            None => Ok(()),
        }
    };
    poll()?;
    budget
        .work(
            u64::try_from(model_bytes.len())
                .map_err(|_| ModelKeyError::SizeOverflow)?
                .saturating_add(1),
        )
        .map_err(|_| ModelKeyError::Denied)?;
    let model = quire_canonical::read_with_reservation(
        model_bytes,
        identity.input_bytes,
        &mut Reserve(budget),
    )
    .map_err(|error| match error {
        quire_canonical::ReadError::ReservationDenied { .. } => ModelKeyError::Denied,
        quire_canonical::ReadError::Allocation { requested } => {
            ModelKeyError::Encoding(EncodingRefusal::Allocation { requested })
        }
        quire_canonical::ReadError::Limit(limit) => ModelKeyError::Encoding(
            EncodingRefusal::Limit(fsl_foundation::diagnostic::LimitExceeded::new(
                fsl_foundation::Setting::IdentityInputBytes,
                identity.input_bytes,
                u128::from(limit.required),
            )),
        ),
        other => ModelKeyError::Encoding(EncodingRefusal::NoEncoding(other.to_string())),
    })?;
    let encoded = writer::encode_admitted(&model, identity.input_bytes, &mut Reserve(budget))
        .map_err(|error| match error {
            quire_canonical::Error::ReservationDenied { .. } => ModelKeyError::Denied,
            other => ModelKeyError::Encoding(EncodingRefusal::of(&other, identity)),
        })?;
    if encoded != model_bytes || !model_form(model.root()) {
        return Err(ModelKeyError::Unsupported("canonical raw model identity"));
    }
    let monitor = monitor
        .map(|monitor| {
            budget
                .work(u64::try_from(monitor.as_bytes().len()).unwrap_or(u64::MAX))
                .map_err(|_| ModelKeyError::Denied)?;
            let parsed = quire_canonical::read_with_reservation(
                monitor.as_bytes(),
                identity.input_bytes,
                &mut Reserve(budget),
            )
            .map_err(|error| match error {
                quire_canonical::ReadError::ReservationDenied { .. } => ModelKeyError::Denied,
                quire_canonical::ReadError::Allocation { requested } => {
                    ModelKeyError::Encoding(EncodingRefusal::Allocation { requested })
                }
                quire_canonical::ReadError::Limit(limit) => ModelKeyError::Encoding(
                    EncodingRefusal::Limit(fsl_foundation::diagnostic::LimitExceeded::new(
                        fsl_foundation::Setting::IdentityInputBytes,
                        identity.input_bytes,
                        u128::from(limit.required),
                    )),
                ),
                other => ModelKeyError::Encoding(EncodingRefusal::NoEncoding(other.to_string())),
            })?;
            let canonical =
                writer::encode_admitted(&parsed, identity.input_bytes, &mut Reserve(budget))
                    .map_err(|error| match error {
                        quire_canonical::Error::ReservationDenied { .. } => ModelKeyError::Denied,
                        other => ModelKeyError::Encoding(EncodingRefusal::of(&other, identity)),
                    })?;
            if canonical != monitor.as_bytes() || !automaton_key(parsed.root()) {
                return Err(ModelKeyError::Unsupported(
                    "canonical formula monitor identity",
                ));
            }
            Ok(parsed)
        })
        .transpose()?;
    let product = Product {
        binding,
        model: model.root(),
        monitor: monitor.as_ref().map(|monitor| monitor.root()),
    };
    let bytes = writer::encode_admitted(&product, identity.input_bytes, &mut Reserve(budget))
        .map_err(|error| match error {
            quire_canonical::Error::ReservationDenied { .. } => ModelKeyError::Denied,
            other => ModelKeyError::Encoding(EncodingRefusal::of(&other, identity)),
        })?;
    poll()?;
    Ok(ProbabilityProductKey::from_canonical_bytes(bytes))
}

fn read<'a>(
    bytes: &[u8],
    max_bytes: u64,
    admission: &RefCell<writer::Admission<'a>>,
) -> Result<quire_canonical::Document, ProbabilityDocumentError> {
    let result =
        quire_canonical::read_with_reservation(bytes, max_bytes, &mut writer::Reserve(admission));
    if let Some(error) = admission.borrow_mut().take_stop() {
        return Err(error);
    }
    let document = result.map_err(|error| match error {
        quire_canonical::ReadError::Limit(limit) => {
            exceeded(ProbabilityDocumentLimit::Bytes, limit.bound, limit.required)
        }
        _ => ProbabilityDocumentError::Malformed,
    })?;
    if writer::encode_reserved(&document, max_bytes, admission)? != bytes {
        return Err(ProbabilityDocumentError::Noncanonical);
    }
    Ok(document)
}

/// Whether `bytes` are a `filament.simulation.state-key/v1` encoding: the
/// RFC 8785 text of a model state in its outer envelope. It reads the bytes
/// alone, so it says nothing of whether a subject has such a state.
///
/// # Errors
///
/// [`quire_canonical::ReadError::Allocation`] or
/// [`quire_canonical::Error::Allocation`], as the latter, when memory runs
/// out before the bytes are judged.
pub(crate) fn is_model_state_key(bytes: &[u8]) -> Result<bool, quire_canonical::Error> {
    let length = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
    let document = match quire_canonical::read(bytes, length) {
        Ok(document) => document,
        Err(quire_canonical::ReadError::Allocation { requested }) => {
            return Err(quire_canonical::Error::Allocation { requested });
        }
        Err(_) => return Ok(false),
    };
    if !model_form(document.root()) {
        return Ok(false);
    }
    // The canonical text of an input can be longer than the input itself, so
    // the comparison, not a byte limit, decides.
    let canonical = quire_canonical::to_vec(&document, quire_canonical::Limits::new(u64::MAX))?;
    Ok(canonical == bytes)
}

// This is only the owner-defined outer model envelope. Typed state content and
// actual state membership are independently rederived from ModelSystem.
pub(super) fn model_form(node: NodeRef<'_>) -> bool {
    match node.node() {
        Node::Object(members) => {
            let fields = [
                "semantic",
                "control",
                "queues",
                "roles",
                "observations",
                "bounds",
                "memory",
            ];
            members.len() == fields.len() + 1
                && matches!(
                    node.get("type").map(|kind| kind.node()),
                    Some(Node::String("simulation-state"))
                )
                && fields.into_iter().all(|field| node.get(field).is_some())
        }
        Node::Array(parts) => timed_model_form(parts.collect()),
        _ => false,
    }
}

#[allow(
    clippy::needless_bool,
    reason = "False exits the whole validator; it is not an absent-deadline value."
)]
#[implements("FR-920-AC-1", "FR-920-AC-2")]
fn timed_model_form(parts: Vec<NodeRef<'_>>) -> bool {
    timed_model_form_for(parts, false)
}

#[implements("FR-920-AC-11", "FSpec-FR-725-AC-14")]
fn timed_model_form_for(parts: Vec<NodeRef<'_>>, general: bool) -> bool {
    let boundary = matches!(
        parts.first().map(|part| part.node()),
        Some(Node::String("boundary-region"))
    );
    if parts.len() != if boundary { 8 } else { 7 }
        || !matches!(
            parts[0].node(),
            Node::String("digital" | "region" | "boundary-region")
        )
        || !matches!(parts[1].node(), Node::Object(_))
        || !model_form(parts[1])
    {
        return false;
    }
    let region = !matches!(parts[0].node(), Node::String("digital"));
    let Node::Array(unit) = parts[2].node() else {
        return false;
    };
    let unit = unit.collect::<Vec<_>>();
    if unit.len() != 2
        || !matches!(unit[0].node(), Node::String("declared"))
        || canonical_count(parts[3]).is_none_or(|scale| scale == 0)
    {
        return false;
    }
    let Node::Array(clocks) = parts[4].node() else {
        return false;
    };
    let clocks = clocks.collect::<Vec<_>>();
    for clock in &clocks {
        let Node::Array(clock) = clock.node() else {
            return false;
        };
        let clock = clock.collect::<Vec<_>>();
        if clock.len() != if region { 4 } else { 3 }
            || if general {
                !matches!(clock[0].node(), Node::Object(_))
            } else {
                !matches!(clock[0].node(), Node::Array(identity) if identity.len() == 3)
            }
        {
            return false;
        }
        let Some(value) = canonical_count(clock[1]) else {
            return false;
        };
        let Some(cap) = canonical_count(clock[2]) else {
            return false;
        };
        if value > cap || region && canonical_count(clock[3]).is_none() {
            return false;
        }
    }
    let has_deadline = match parts[5].node() {
        Node::Null => false,
        Node::Array(deadline) => {
            let deadline = deadline.collect::<Vec<_>>();
            // FR-920: `["elapsed",W,e]` carries `null` before activation.
            let elapsed = matches!(
                deadline.first().map(|part| part.node()),
                Some(Node::String("elapsed"))
            );
            // FR-920: a time-window measure's `["window",H,w]`, digital only.
            let window = matches!(
                deadline.first().map(|part| part.node()),
                Some(Node::String("window"))
            );
            let commit = general
                && matches!(
                    deadline.first().map(|part| part.node()),
                    Some(Node::String("commit"))
                );
            if window && region {
                return false;
            }
            if deadline.len() != if region { 4 } else { 3 }
                || if general {
                    !commit
                } else {
                    !(elapsed || window || matches!(deadline[0].node(), Node::String("deadline")))
                }
                || canonical_count(deadline[1]).is_none()
                || canonical_count(deadline[2]).is_none()
                    && !(elapsed && matches!(deadline[2].node(), Node::Null))
                || region && canonical_count(deadline[3]).is_none()
            {
                return false;
            }
            true
        }
        _ => return false,
    };
    if boundary {
        let Node::Array(corner) = parts[7].node() else {
            return false;
        };
        let corner = corner.collect::<Vec<_>>();
        if corner.len() != clocks.len() + usize::from(has_deadline)
            || corner
                .iter()
                .any(|coordinate| canonical_count(*coordinate).is_none())
        {
            return false;
        }
    }
    matches!(
        parts[6].node(),
        Node::String("running" | "idle-ready" | "idle-delayed" | "idle-entry")
    )
}

/// Explicit General-family admission. Ordinary and reset document paths keep
/// their original model and monitor grammar.
#[implements("FR-920-AC-11", "FR-196-AC-28", "FSpec-FR-725-AC-14")]
pub(super) fn admit_general_parts(
    parts: &[NodeRef<'_>],
    limits: ProbabilityDocumentLimits,
) -> Result<(), ProbabilityDocumentError> {
    let malformed = ProbabilityDocumentError::Malformed;
    if parts.len() != 8 {
        return Err(malformed);
    }
    admit_activation(parts, true)?;
    if !matches!(parts[6].node(), Node::Null) {
        return Err(malformed);
    }
    let Node::Array(model) = parts[4].node() else {
        return Err(malformed);
    };
    let model = model.collect::<Vec<_>>();
    let [tag, body] = model.as_slice() else {
        return Err(malformed);
    };
    let Node::Array(timed) = body.node() else {
        return Err(malformed);
    };
    if !matches!(tag.node(), Node::String("filament.simulation.state-key/v1"))
        || !timed_model_form_for(timed.collect(), true)
    {
        return Err(malformed);
    }
    let value = |node: NodeRef<'_>| {
        let bytes = quire_canonical::to_vec(&node, quire_canonical::Limits::new(limits.bytes))
            .map_err(|_| ProbabilityDocumentError::Malformed)?;
        serde_json::from_slice::<Value>(&bytes).map_err(|_| ProbabilityDocumentError::Malformed)
    };
    super::super::region_key::admit_general_model(&value(*body)?)
        .map_err(|_| ProbabilityDocumentError::Malformed)?;
    let control = super::GeneralLongRunControl::from_json(&value(parts[5])?, limits)?;
    if matches!(parts[3].node(), Node::String("waiting")) && control.held() {
        return Err(malformed);
    }
    match (&control, parts[7].node()) {
        (super::GeneralLongRunControl::Operation { identity, .. }, Node::Array(pending)) => {
            let pending = pending.collect::<Vec<_>>();
            let [tag, schedule, random] = pending.as_slice() else {
                return Err(malformed);
            };
            if !matches!(tag.node(), Node::String("drawn"))
                || !matches!(random.node(), Node::Array(_))
            {
                return Err(malformed);
            }
            let bytes =
                quire_canonical::to_vec(schedule, quire_canonical::Limits::new(limits.bytes))
                    .map_err(|_| ProbabilityDocumentError::Malformed)?;
            if crate::Schedule::read_canonical(&bytes)
                .map_err(|_| ProbabilityDocumentError::Malformed)?
                != **identity
            {
                return Err(malformed);
            }
        }
        (super::GeneralLongRunControl::Operation { .. }, _) => return Err(malformed),
        (_, Node::Null) => {}
        (super::GeneralLongRunControl::Tied { remaining, .. }, Node::Array(pending)) => {
            let pending = pending.collect::<Vec<_>>();
            let [tag, schedules] = pending.as_slice() else {
                return Err(malformed);
            };
            let Node::Array(schedules) = schedules.node() else {
                return Err(malformed);
            };
            if !matches!(tag.node(), Node::String("tied")) || schedules.len() != remaining.len() {
                return Err(malformed);
            }
            for (schedule, expected) in schedules.zip(remaining) {
                let bytes =
                    quire_canonical::to_vec(&schedule, quire_canonical::Limits::new(limits.bytes))
                        .map_err(|_| ProbabilityDocumentError::Malformed)?;
                if crate::Schedule::read_canonical(&bytes)
                    .map_err(|_| ProbabilityDocumentError::Malformed)?
                    != *expected
                {
                    return Err(malformed);
                }
            }
        }
        _ => return Err(malformed),
    }
    Ok(())
}

fn canonical_count(node: NodeRef<'_>) -> Option<u64> {
    let Node::String(text) = node.node() else {
        return None;
    };
    let value = text.parse::<u64>().ok()?;
    (value.to_string() == text).then_some(value)
}

fn automaton_key(node: NodeRef<'_>) -> bool {
    let Node::Array(mut parts) = node.node() else {
        return false;
    };
    if parts.len() != 3
        || !matches!(
            parts.next().map(|part| part.node()),
            Some(Node::String("filament.automaton-state-key/v1"))
        )
    {
        return false;
    }
    matches!(parts.next().map(|part| part.node()), Some(Node::Array(context)) if context.len() == 4)
        && matches!(parts.next().map(|part| part.node()), Some(Node::Array(state)) if state.len() > 0)
}

/// The `on each` instance and activation phase members of a key (FR-196).
struct Activated<'a> {
    key: NodeRef<'a>,
    instance: &'a ObjectReference,
    phase: &'static str,
}
impl Encode for Activated<'_> {
    fn encode_into<S: Sink + ?Sized>(
        &self,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), quire_canonical::Error> {
        let Node::Array(parts) = self.key.node() else {
            return Err(quire_canonical::Error::Serialize(
                "a key is an array".into(),
            ));
        };
        writer.begin_array()?;
        for (index, part) in parts.enumerate() {
            match index {
                2 => fsl_eval::simulation::model::encode_reference(self.instance, writer)?,
                3 => writer.string(self.phase)?,
                _ => part.encode_into(writer)?,
            }
        }
        writer.end_array()
    }
}

/// `key` with its `instance` and `activation` members set.
pub(crate) fn activated_product_key(
    key: &ProbabilityProductKey,
    instance: &ObjectReference,
    phase: ActivationPhase,
    limits: ProbabilityDocumentIoLimits,
    cancel: &Cancel,
) -> Result<ProbabilityProductKey, ProbabilityDocumentError> {
    poll(cancel)?;
    let admission = RefCell::new(writer::Admission::with_used(
        limits.storage_bytes,
        cancel,
        0,
    ));
    let parsed = read(key.as_bytes(), limits.bytes, &admission)?;
    let Node::Array(parts) = parsed.root().node() else {
        return Err(ProbabilityDocumentError::Malformed);
    };
    if parts.len() != 8 {
        return Err(ProbabilityDocumentError::Malformed);
    }
    let activated = Activated {
        key: parsed.root(),
        instance,
        phase: phase.tag(),
    };
    let bytes = writer::encode_reserved(&activated, limits.bytes, &admission)?;
    poll(cancel)?;
    Ok(ProbabilityProductKey::from_canonical_bytes(bytes))
}

#[implements("FR-196-AC-14", "FR-920-AC-1", "FR-920-AC-2")]
pub(super) fn admit_parts(
    parts: &[NodeRef<'_>],
    on_each: bool,
) -> Result<(), ProbabilityDocumentError> {
    admit_activation(parts, on_each)?;
    admit_ordinary_parts(parts)
}

#[implements("FR-196-AC-14", "FR-196-AC-28", "FSpec-FR-725-AC-14")]
fn admit_activation(parts: &[NodeRef<'_>], on_each: bool) -> Result<(), ProbabilityDocumentError> {
    let instance = !matches!(parts[2].node(), Node::Null);
    let phase = matches!(parts[3].node(), Node::String("waiting" | "active"));
    if instance != phase
        || (!on_each && instance)
        || (!instance && !matches!(parts[3].node(), Node::Null))
    {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    Ok(())
}

#[implements("FR-196-AC-14", "FR-920-AC-1", "FR-920-AC-2")]
fn admit_ordinary_parts(parts: &[NodeRef<'_>]) -> Result<(), ProbabilityDocumentError> {
    let Node::Array(mut model) = parts[4].node() else {
        return Err(ProbabilityDocumentError::Malformed);
    };
    if model.len() != 2
        || !matches!(
            model.next().map(|part| part.node()),
            Some(Node::String("filament.simulation.state-key/v1"))
        )
    {
        return Err(ProbabilityDocumentError::Malformed);
    }
    let Some(state) = model.next().filter(|state| model_form(*state)) else {
        return Err(ProbabilityDocumentError::Malformed);
    };
    let window = window_key(state);
    match parts[5].node() {
        Node::Null => {}
        Node::Array(mut monitor) if monitor.len() == 2 => {
            let tag = monitor.next().map(|part| part.node());
            let member = monitor.next();
            let formula =
                matches!(tag, Some(Node::String("formula"))) && member.is_some_and(automaton_key);
            // FR-196's `["window",residual]`: its normal form and fraction
            // ranks are read by the timed checker's own window reader, which
            // knows the claim.
            let window = matches!(tag, Some(Node::String("window")))
                && member.is_some_and(|member| matches!(member.node(), Node::Array(_)));
            if !(formula || window) {
                return Err(ProbabilityDocumentError::Malformed);
            }
        }
        Node::Array(mut monitor) if monitor.len() == 3 => {
            let tag = monitor.next().map(|part| part.node());
            let second = monitor.next();
            let third = monitor.next();
            let deadline = matches!(tag, Some(Node::String("deadline")))
                && matches!(
                    second.map(|part| part.node()),
                    Some(Node::String("eventually" | "always" | "until"))
                )
                && matches!(
                    third.map(|part| part.node()),
                    Some(Node::String("pending" | "accept" | "reject"))
                );
            // FR-920: an elapsed measure's `["measure",null,phase]`; a
            // time-window measure's also takes `unactivated`, and its
            // fraction is `["fraction",null,phase]`.
            let measure = matches!(tag, Some(Node::String("measure")))
                && matches!(second.map(|part| part.node()), Some(Node::Null))
                && match third.map(|part| part.node()) {
                    Some(Node::String("inactive" | "active" | "complete" | "censored")) => true,
                    Some(Node::String("unactivated")) => window,
                    _ => false,
                };
            let fraction = window
                && matches!(tag, Some(Node::String("fraction")))
                && matches!(second.map(|part| part.node()), Some(Node::Null))
                && matches!(
                    third.map(|part| part.node()),
                    Some(Node::String("collecting" | "complete"))
                );
            if !(deadline || measure || fraction) {
                return Err(ProbabilityDocumentError::Malformed);
            }
        }
        _ => return Err(ProbabilityDocumentError::Unsupported),
    }
    match (window, parts[6].node()) {
        (_, Node::Null) => {}
        // FR-920: only a time-window measure's key carries an accumulator.
        (true, Node::Array(accumulator)) if window_accumulator(accumulator.clone()) => {}
        (true, _) => return Err(ProbabilityDocumentError::Malformed),
        (false, _) => return Err(ProbabilityDocumentError::Unsupported),
    }
    match parts.get(7).map(|part| part.node()) {
        None | Some(Node::Null) => {}
        Some(Node::Array(pending)) => match pending_form(pending) {
            PendingForm::Tied => {}
            // FR-920: a pending member that mixes its alternatives.
            PendingForm::Mixed => return Err(ProbabilityDocumentError::Malformed),
            PendingForm::Other => return Err(ProbabilityDocumentError::Unsupported),
        },
        Some(_) => return Err(ProbabilityDocumentError::Unsupported),
    }
    if parts[8..]
        .iter()
        .any(|part| !matches!(part.node(), Node::Null))
    {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    Ok(())
}

/// Whether a timed model member's claim-clock slot is a time-window
/// measure's `["window",H,w]`.
fn window_key(model: NodeRef<'_>) -> bool {
    let Node::Array(parts) = model.node() else {
        return false;
    };
    matches!(
        parts.clone().nth(5).map(|slot| slot.node()),
        Some(Node::Array(slot)) if matches!(
            slot.clone().next().map(|tag| tag.node()),
            Some(Node::String("window"))
        )
    )
}

/// FR-920's accumulator of a time-window measure, in FR-196's encoding:
/// `["steps",activated,amount]`, `["reward",activated,reward,unit,amount]`
/// or `["weighted-fraction",reward,unit,true_sum,total_sum]`. The values
/// themselves are the rebuild's to compare.
fn window_accumulator(accumulator: quire_canonical::Items<'_>) -> bool {
    let parts = accumulator.collect::<Vec<_>>();
    let above = |part: NodeRef<'_>| {
        matches!(part.node(), Node::Array(tag)
            if tag.len() == 1 && matches!(tag.clone().next().map(|tag| tag.node()), Some(Node::String("above-bound"))))
    };
    let rational = |part: NodeRef<'_>| {
        matches!(part.node(), Node::Array(pair)
            if pair.len() == 2 && pair.clone().all(|term| matches!(term.node(), Node::String(_))))
    };
    let reward =
        |part: NodeRef<'_>| matches!(part.node(), Node::Array(reward) if reward.len() == 2);
    let unit = |part: NodeRef<'_>| matches!(part.node(), Node::Null | Node::Array(_));
    match parts.first().map(|tag| tag.node()) {
        Some(Node::String("steps")) => {
            parts.len() == 3
                && matches!(parts[1].node(), Node::Bool(_))
                && (matches!(parts[2].node(), Node::String(_)) || above(parts[2]))
        }
        Some(Node::String("reward")) => {
            parts.len() == 5
                && matches!(parts[1].node(), Node::Bool(_))
                && reward(parts[2])
                && unit(parts[3])
                && (rational(parts[4]) || above(parts[4]))
        }
        Some(Node::String("weighted-fraction")) => {
            parts.len() == 5
                && reward(parts[1])
                && unit(parts[2])
                && rational(parts[3])
                && rational(parts[4])
        }
        _ => false,
    }
}

/// The alternative a non-null `pending` member of a document key has.
enum PendingForm {
    /// FR-920's `["tied",remaining]`, each entry of `remaining` a three-part
    /// schedule. Whether the identities are the ones the race tied, still
    /// enabled and in canonical order is decided by the rebuild, not here.
    Tied,
    /// A `"tied"` tag in another shape, or the drawn form with an array of
    /// schedules in its schedule's place: the alternatives mixed.
    Mixed,
    /// Any other member, which this reader does not admit.
    Other,
}

fn pending_form(mut pending: quire_canonical::Items<'_>) -> PendingForm {
    let length = pending.len();
    let tag = pending.next().map(|part| part.node());
    let second = pending.next().map(|part| part.node());
    let schedules = |items: quire_canonical::Items<'_>| {
        items
            .map(|schedule| schedule.node())
            .all(|schedule| matches!(schedule, Node::Array(parts) if parts.len() == 3))
    };
    match (tag, second) {
        (Some(Node::String("tied")), Some(Node::Array(remaining)))
            if length == 2 && schedules(remaining.clone()) =>
        {
            PendingForm::Tied
        }
        (Some(Node::String("tied")), _) => PendingForm::Mixed,
        (Some(Node::String("drawn")), Some(Node::Array(schedule)))
            if schedule.clone().next().is_some() && schedules(schedule.clone()) =>
        {
            PendingForm::Mixed
        }
        _ => PendingForm::Other,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[trace("TC-636", "FR-201-AC-22", "FR-282-AC-17")]
    #[test]
    fn model_keys_share_the_exact_cumulative_graph_storage_ceiling() {
        let models = [
            super::super::tests::model_bytes(0),
            super::super::tests::model_bytes(1),
        ];
        let cancel = Cancel::new();
        let defaults = ProbabilityDocumentIoLimits::default();
        let mut used = 0;
        let mut expected = Vec::new();
        let mut individual = 0;
        for model in models {
            let mut own = 0;
            let key =
                model_product_key_with_storage(None, model, None, defaults, &cancel, &mut own)
                    .unwrap();
            individual = individual.max(own);
            expected.push(key);
            model_product_key_with_storage(None, model, None, defaults, &cancel, &mut used)
                .unwrap();
        }
        let required = used;
        assert!(
            required > individual,
            "shared graph storage must accumulate across distinct model keys"
        );
        for bound in [required, required - 1, individual] {
            let limits = ProbabilityDocumentIoLimits {
                storage_bytes: bound,
                ..defaults
            };
            let mut used = 0;
            for (index, model) in models.into_iter().enumerate() {
                let result =
                    model_product_key_with_storage(None, model, None, limits, &cancel, &mut used);
                if index == 0 || bound == required {
                    assert_eq!(result.unwrap(), expected[index]);
                } else {
                    assert!(matches!(
                        result,
                        Err(ProbabilityDocumentError::Limit {
                            limit: ProbabilityDocumentLimit::StorageBytes,
                            bound: actual_bound,
                            actual,
                        }) if actual_bound == bound && actual > bound
                    ));
                }
            }
            if bound == required {
                assert_eq!(used, required);
            }
        }
        for model in models {
            assert!(model_product_key(
                None,
                model,
                None,
                ProbabilityDocumentIoLimits {
                    storage_bytes: individual,
                    ..defaults
                },
                &cancel,
            )
            .is_ok());
        }
    }

    #[trace("FR-196-AC-6", "FR-201-AC-9", "FR-255-AC-1")]
    #[test]
    fn real_model_form_is_embedded_once_under_exact_constructor_budgets() {
        let model = super::super::tests::model_bytes(0);
        let cancel = Cancel::new();
        let make = |limits| {
            ProbabilityProductKey::for_model_state_with_limits(None, model, limits, &cancel)
        };
        let expected = make(ProbabilityDocumentIoLimits::default()).unwrap();
        let parsed: Value = serde_json::from_slice(expected.as_bytes()).unwrap();
        assert_eq!(
            parsed[4],
            json!([
                "filament.simulation.state-key/v1",
                serde_json::from_slice::<Value>(model).unwrap()
            ])
        );
        for offered in [
            b"arbitrary bytes".as_slice(),
            br#""model""#,
            expected.as_bytes(),
        ] {
            assert!(
                ProbabilityProductKey::for_model_state(None, offered).is_err(),
                "only the actual bare owner form is accepted"
            );
        }
        for limits in [
            ProbabilityDocumentIoLimits {
                bytes: model.len() as u64 - 1,
                storage_bytes: 1_000_000,
            },
            ProbabilityDocumentIoLimits {
                bytes: 1_000_000,
                storage_bytes: 0,
            },
        ] {
            assert!(
                matches!(make(limits), Err(ProbabilityDocumentError::Limit { bound, actual, .. }) if actual > bound)
            );
        }
        let mut exact = ProbabilityDocumentIoLimits {
            bytes: expected.as_bytes().len() as u64,
            storage_bytes: 0,
        };
        loop {
            match make(exact) {
                Err(ProbabilityDocumentError::Limit {
                    limit: ProbabilityDocumentLimit::StorageBytes,
                    actual,
                    ..
                }) => exact.storage_bytes = actual,
                Ok(key) => {
                    assert_eq!(key, expected);
                    break;
                }
                other => panic!("constructor exact-budget control: {other:?}"),
            }
        }
        assert!(matches!(
            make(ProbabilityDocumentIoLimits {
                bytes: exact.bytes - 1,
                ..exact
            }),
            Err(ProbabilityDocumentError::Limit {
                limit: ProbabilityDocumentLimit::Bytes,
                ..
            })
        ));
        assert!(matches!(
            make(ProbabilityDocumentIoLimits {
                storage_bytes: exact.storage_bytes - 1,
                ..exact
            }),
            Err(ProbabilityDocumentError::Limit {
                limit: ProbabilityDocumentLimit::StorageBytes,
                ..
            })
        ));
        let cancel = Cancel::new();
        cancel.cancel(CancelCause::Deadline);
        assert_eq!(
            ProbabilityProductKey::for_model_state_with_limits(None, model, exact, &cancel),
            Err(ProbabilityDocumentError::Cancelled(CancelCause::Deadline))
        );
    }

    /// FR-920: a key whose claim-clock slot is `["window",H,w]` admits the
    /// time-window measure's monitor and accumulator shapes; the same members
    /// on another key, or a malformed accumulator, are not admitted.
    #[trace("FSpec-FR-725-AC-4")]
    #[test]
    fn a_window_key_admits_the_window_monitor_and_accumulators() {
        let discrete: Value = serde_json::from_slice(super::super::tests::model_bytes(0)).unwrap();
        let key = |window: bool, monitor: Value, accumulator: Value| {
            let encoded = crate::digital_probability_product_key(crate::DigitalProductKeyInput {
                binding: None,
                discrete: discrete.clone(),
                unit: json!(["declared", ["package", "model", "unit", 0]]),
                scale: 1,
                clocks: Vec::new(),
                deadline: (!window).then_some(crate::DigitalDeadlineKey {
                    limit: 5,
                    elapsed: 2,
                }),
                tail: crate::DigitalTail::Running,
                monitor: Some(monitor),
                accumulator: Some(accumulator),
                pending: None,
                elapsed: None,
                window: window.then_some((5, 2)),
            })
            .unwrap();
            let parsed: Value = serde_json::from_slice(encoded.as_bytes()).unwrap();
            let bytes = serde_json::to_vec(&parsed).unwrap();
            let document = quire_canonical::read_bounded(&bytes, 1 << 20, 1 << 20).unwrap();
            let Node::Array(parts) = document.root().node() else {
                panic!("a key is an array");
            };
            admit_parts(&parts.collect::<Vec<_>>(), false)
        };
        let reward = json!([["package", "model", "reward", 1], "cost"]);
        let steps = json!(["steps", true, "2"]);
        let accumulate = json!(["reward", true, reward, null, ["4", "1"]]);
        let fraction = json!(["weighted-fraction", reward, null, ["3", "1"], ["4", "1"]]);
        let measure = |phase: &str| json!(["measure", null, phase]);
        let collecting = json!(["fraction", null, "collecting"]);
        assert_eq!(key(true, measure("active"), steps.clone()), Ok(()));
        assert_eq!(
            key(
                true,
                measure("unactivated"),
                json!(["steps", false, ["above-bound"]])
            ),
            Ok(())
        );
        assert_eq!(key(true, measure("censored"), accumulate.clone()), Ok(()));
        assert_eq!(key(true, collecting.clone(), fraction.clone()), Ok(()));
        assert_eq!(
            key(false, measure("active"), steps),
            Err(ProbabilityDocumentError::Unsupported)
        );
        assert_eq!(
            key(false, collecting, fraction.clone()),
            Err(ProbabilityDocumentError::Malformed)
        );
        assert_eq!(
            key(true, measure("active"), json!(["steps", true])),
            Err(ProbabilityDocumentError::Malformed)
        );
        assert_eq!(
            key(true, measure("pending"), fraction),
            Err(ProbabilityDocumentError::Malformed)
        );
    }
}
