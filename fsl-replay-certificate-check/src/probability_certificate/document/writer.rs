// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrowed canonical event source: no wire row vectors or JSON trees.

use std::cell::RefCell;

use super::*;
pub(super) use crate::product_action::key_scope::encode_admitted;
use filament_canonical::{Encode, Error, Reservation, ReservationDenied, Sink, Writer};
use ix_trace_rs::implements;

pub(super) struct Admission<'a> {
    used: u64,
    bound: u64,
    cancel: &'a Cancel,
    stopped: Option<ProbabilityDocumentError>,
}

impl<'a> Admission<'a> {
    pub(super) fn new(bound: u64, cancel: &'a Cancel) -> Self {
        Self {
            used: 0,
            bound,
            cancel,
            stopped: None,
        }
    }
    pub(super) fn with_used(bound: u64, cancel: &'a Cancel, used: u64) -> Self {
        Self {
            used,
            ..Self::new(bound, cancel)
        }
    }
    pub(super) fn used(&self) -> u64 {
        self.used
    }
    pub(super) fn take_stop(&mut self) -> Option<ProbabilityDocumentError> {
        self.stopped.take()
    }
    pub(super) fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        if let Err(error) = poll(self.cancel) {
            self.stopped = Some(error);
            return Err(ReservationDenied);
        }
        let actual = self.used.saturating_add(bytes as u64);
        if actual > self.bound {
            self.stopped = Some(exceeded(
                ProbabilityDocumentLimit::StorageBytes,
                self.bound,
                actual,
            ));
            return Err(ReservationDenied);
        }
        self.used = actual;
        Ok(())
    }
}

pub(super) struct Reserve<'a, 'c>(pub(super) &'a RefCell<Admission<'c>>);
impl Reservation for Reserve<'_, '_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.0.borrow_mut().reserve(bytes)
    }
}

struct Events<'a> {
    document: &'a ProbabilityCertificateDocument,
    positive_infinity_values: &'a [ProbabilityProductKey],
    cyclic_mdp: bool,
    fair_mdp: bool,
    fairness: &'a [super::fairness::Record],
    role: CertificateRole,
    text: Text<'a>,
}

pub(super) struct Text<'a> {
    limits: ProbabilityDocumentLimits,
    cancel: &'a Cancel,
    bounds: &'a filament_exact::Bounds,
    storage: filament_exact::StorageBudget,
    stopped: RefCell<Option<ProbabilityDocumentError>>,
    #[cfg(test)]
    texts: std::cell::Cell<usize>,
}

impl<'a> Text<'a> {
    /// A text source that renders integers under `bounds` and `storage`, the
    /// caller's check route.
    pub(super) fn new(
        limits: ProbabilityDocumentLimits,
        cancel: &'a Cancel,
        bounds: &'a filament_exact::Bounds,
        storage: filament_exact::StorageBudget,
    ) -> Self {
        Self {
            limits,
            cancel,
            bounds,
            storage,
            stopped: RefCell::new(None),
            #[cfg(test)]
            texts: std::cell::Cell::new(0),
        }
    }
    pub(super) fn limits(&self) -> ProbabilityDocumentLimits {
        self.limits
    }
    pub(super) fn cancel(&self) -> &'a Cancel {
        self.cancel
    }
    pub(super) fn bounds(&self) -> &'a filament_exact::Bounds {
        self.bounds
    }
    pub(super) fn storage(&self) -> filament_exact::StorageBudget {
        self.storage.clone()
    }
    pub(super) fn take_stop(&self) -> Option<ProbabilityDocumentError> {
        self.stopped.borrow_mut().take()
    }

    pub(super) fn poll(&self) -> Result<(), Error> {
        poll(self.cancel).map_err(|error| {
            *self.stopped.borrow_mut() = Some(error);
            Error::ReservationDenied { requested: 0 }
        })
    }

    fn text_reserved(&self) {
        #[cfg(test)]
        self.texts.set(self.texts.get() + 1);
    }

    /// Account the exact emitted string length before its transport allocation.
    fn string_bytes<S: Sink + ?Sized>(
        &self,
        writer: &Writer<'_, S>,
        len: usize,
        separator: bool,
    ) -> Result<(), Error> {
        let required = writer
            .produced()
            .saturating_add(len as u64)
            .saturating_add(2 + u64::from(separator));
        if required > self.limits.bytes {
            return Err(Error::Limit(filament_canonical::LimitExceeded {
                kind: filament_canonical::LimitKind::CanonicalBytes,
                bound: self.limits.bytes,
                required,
            }));
        }
        Ok(())
    }

    pub(super) fn key<S: Sink + ?Sized>(
        &self,
        key: &ProbabilityProductKey,
        writer: &mut Writer<'_, S>,
        separator: bool,
    ) -> Result<(), Error> {
        self.poll()?;
        let len = base64::encoded_len(key.as_bytes().len(), false).ok_or(Error::Allocation {
            requested: usize::MAX,
        })?;
        self.string_bytes(writer, len, separator)?;
        writer.reserve(len)?;
        self.text_reserved();
        let mut text = String::new();
        text.try_reserve_exact(len)
            .map_err(|_| Error::Allocation { requested: len })?;
        URL_SAFE_NO_PAD.encode_string(key.as_bytes(), &mut text);
        writer.string(&text)
    }

    pub(super) fn integer<S: Sink + ?Sized>(
        &self,
        integer: &Integer,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), Error> {
        self.poll()?;
        let bits = integer.magnitude_bits();
        if bits > self.limits.scalar_bits {
            *self.stopped.borrow_mut() = Some(exceeded(
                ProbabilityDocumentLimit::RationalBits,
                self.limits.scalar_bits,
                bits,
            ));
            return Err(Error::ReservationDenied { requested: 0 });
        }
        // The bit count bounds the decimal digit count. Admit that transport
        // capacity before invoking the kernel's bounded decimal conversion;
        // it refuses oversized output before allocating its output string and
        // never populates the integer's lazy BigInt cache.
        let capacity = usize::try_from(bits.saturating_add(u64::from(integer.is_negative())))
            .map_err(|_| Error::Allocation {
                requested: usize::MAX,
            })?;
        // Even zero has one digit, plus JSON quotes.
        self.string_bytes(writer, 1 + usize::from(integer.is_negative()), false)?;
        writer.reserve(capacity)?;
        let remaining = self
            .limits
            .bytes
            .saturating_sub(writer.produced())
            .saturating_sub(2);
        let rendered = fsl_foundation::scalar_wire::integer_text(
            integer,
            remaining,
            self.bounds,
            &self.storage,
        )
        .map_err(|stop| match stop {
            // Text past the document's remaining bytes is the document limit.
            filament_exact::Stop::ValueLimit {
                limit: filament_exact::LimitKind::TextInputBytes,
                bound,
                needed,
            } if bound == remaining => Error::Limit(filament_canonical::LimitExceeded {
                kind: filament_canonical::LimitKind::CanonicalBytes,
                bound: self.limits.bytes,
                required: writer
                    .produced()
                    .saturating_add(match needed {
                        filament_exact::Needed::Exact(amount)
                        | filament_exact::Needed::AtLeast(amount) => amount,
                        filament_exact::Needed::Unrepresentable => u64::MAX,
                    })
                    .saturating_add(2),
            }),
            stop => {
                *self.stopped.borrow_mut() = Some(ProbabilityDocumentError::Kernel(Box::new(stop)));
                Error::ReservationDenied { requested: 0 }
            }
        })?;
        self.text_reserved();
        writer.string(&rendered)
    }
    pub(super) fn unit<S: Sink + ?Sized>(
        &self,
        unit: Option<&filament_exact::UnitId>,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), Error> {
        self.poll()?;
        fsl_foundation::scalar_wire::unit(unit, writer, |value, writer| self.integer(value, writer))
    }
}

impl Events<'_> {
    fn rational<S: Sink + ?Sized>(
        &self,
        value: &Rational,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), Error> {
        writer.begin_object()?;
        writer.name("denominator")?;
        self.text.integer(value.denominator(), writer)?;
        writer.name("numerator")?;
        self.text.integer(value.numerator(), writer)?;
        writer.end_object()
    }

    fn value_row<S: Sink + ?Sized>(
        &self,
        state: &ProbabilityProductKey,
        value: Option<&Rational>,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), Error> {
        self.text.poll()?;
        writer.begin_object()?;
        writer.name("state")?;
        self.text.key(state, writer, false)?;
        writer.name("value")?;
        if let Some(value) = value {
            self.rational(value, writer)?;
        } else {
            writer.begin_object()?;
            writer.name("positive_infinity")?;
            writer.bool(true)?;
            writer.end_object()?;
        }
        writer.end_object()
    }

    fn text<S: Sink + ?Sized>(&self, text: &str, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        self.text.poll()?;
        self.text.string_bytes(writer, text.len(), false)?;
        writer.string(text)
    }

    /// The `chain` member of a refutation document (FR-922 "Behavior").
    fn chain<S: Sink + ?Sized>(
        &self,
        chain: &TimedChain,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), Error> {
        writer.name("chain")?;
        writer.begin_object()?;
        writer.name("initial")?;
        writer.integer(i128::from(chain.initial))?;
        writer.name("states")?;
        writer.begin_array()?;
        for state in &chain.states {
            self.text.poll()?;
            writer.begin_object()?;
            writer.name("action")?;
            self.text(&state.action, writer)?;
            writer.name("branches")?;
            writer.begin_array()?;
            for branch in &state.branches {
                writer.begin_object()?;
                writer.name("probability")?;
                self.rational(&branch.probability, writer)?;
                writer.name("target")?;
                writer.integer(i128::from(branch.target))?;
                writer.end_object()?;
            }
            writer.end_array()?;
            writer.name("delay")?;
            self.rational(&state.delay, writer)?;
            writer.name("goal")?;
            writer.bool(state.goal)?;
            writer.name("state")?;
            self.text(&state.state, writer)?;
            writer.end_object()?;
        }
        writer.end_array()?;
        writer.name("value")?;
        self.rational(&chain.value, writer)?;
        writer.end_object()
    }
}

impl Encode for Events<'_> {
    #[implements("FR-203-AC-32", "FR-204-AC-21", "FR-877-AC-6", "FR-921-AC-21")]
    #[implements("FR-877-AC-3", "FR-877-AC-18")]
    fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        self.text.poll()?;
        let vacuous_elapsed_quantile = self.document.values.is_empty()
            && self.document.ranking.is_empty()
            && self.document.targets.is_empty()
            && self
                .document
                .timed
                .as_ref()
                .is_some_and(|timed| timed.form == TimedProbabilityForm::ElapsedQuantile);
        writer.begin_object()?;
        if vacuous_elapsed_quantile {
            writer.name("conditional")?;
            writer.begin_object()?;
            writer.name("mode")?;
            writer.string("vacuous")?;
            writer.end_object()?;
        }
        writer.name("identity")?;
        writer.begin_object()?;
        writer.name("model")?;
        match self.document.identity.model() {
            Some(model) => writer.string(model.as_str())?,
            None => writer.null()?,
        }
        writer.name("node_id")?;
        fsl_foundation::node_wire::encode_node_key(self.document.identity.node(), writer)?;
        writer.name("ordinal")?;
        writer.integer(i128::from(self.document.identity.ordinal()))?;
        writer.end_object()?;
        writer.name("kind")?;
        // FR-877: a `>=` quantile is decided by the transform's maximum and
        // certified by an `upper` document.
        writer.string(if vacuous_elapsed_quantile {
            "conditional"
        } else if self.role == CertificateRole::Claim
            && matches!(
                self.document.optimization,
                ProbabilityObjective::Maximum | ProbabilityObjective::WorkloadMaximum
            )
            && self
                .document
                .timed
                .as_ref()
                .is_some_and(|timed| timed.form == TimedProbabilityForm::ElapsedQuantile)
        {
            "upper"
        } else {
            "exact"
        })?;
        writer.name("objective")?;
        writer.begin_object()?;
        if let Some(event) = self.document.event {
            writer.name("event")?;
            writer.string(match event {
                ProbabilityStateEvent::Until => "until",
                ProbabilityStateEvent::Always => "always",
            })?;
            if !(self.cyclic_mdp || self.document.cyclic_dtmc) {
                writer.name("failures")?;
                writer.begin_array()?;
                for (index, key) in self.document.failures.iter().enumerate() {
                    self.text.key(key, writer, index != 0)?;
                }
                writer.end_array()?;
            }
        }
        writer.name("fairness")?;
        writer.begin_array()?;
        for constraint in self.fairness {
            self.text.poll()?;
            constraint.encode_into(writer)?;
        }
        writer.end_array()?;
        writer.name("optimization")?;
        writer.string(match self.document.optimization {
            ProbabilityObjective::Minimum => "minimum",
            ProbabilityObjective::Maximum => "maximum",
            ProbabilityObjective::Workload => "workload",
            ProbabilityObjective::WorkloadMinimum => "workload-minimum",
            ProbabilityObjective::WorkloadMaximum => "workload-maximum",
        })?;
        writer.name("profile")?;
        writer.string(if self.fair_mdp {
            FAIR_MDP_PROFILE
        } else if self.document.timed.is_some() {
            TIMED_PROFILE
        } else if !self.fairness.is_empty() {
            BOUNDED_FAIR_PROFILE
        } else if self.cyclic_mdp && self.document.reward.is_some() {
            CYCLIC_MDP_REWARD_PROFILE
        } else if self.cyclic_mdp && self.document.event.is_some() {
            CYCLIC_MDP_STATE_PROFILE
        } else if self.cyclic_mdp {
            CYCLIC_MDP_PROFILE
        } else if self.document.cyclic_dtmc && self.document.reward.is_some() {
            CYCLIC_REWARD_PROFILE
        } else if self.document.cyclic_dtmc && self.document.event.is_some() {
            CYCLIC_STATE_PROFILE
        } else if self.document.cyclic_dtmc {
            CYCLIC_PROFILE
        } else if self.document.reward.is_some() {
            REWARD_PROFILE
        } else if self.document.event.is_some() {
            STATE_PROFILE
        } else {
            PROFILE
        })?;
        if let Some(reward) = &self.document.reward {
            writer.name("reward")?;
            writer.begin_array()?;
            fsl_foundation::node_wire::encode_node_key(&reward.model, writer)?;
            writer.string(reward.name.as_str())?;
            writer.end_array()?;
        }
        writer.name("targets")?;
        writer.begin_array()?;
        for (index, key) in self.document.targets.iter().enumerate() {
            self.text.key(key, writer, index != 0)?;
        }
        writer.end_array()?;
        if let Some(timed) = &self.document.timed {
            writer.name("timed")?;
            writer.begin_object()?;
            if let Some(chain) = &timed.chain {
                self.chain(chain, writer)?;
            }
            writer.name("form")?;
            writer.string(match timed.form {
                TimedProbabilityForm::Reach => "reach",
                TimedProbabilityForm::Until => "until",
                TimedProbabilityForm::Always => "always",
                TimedProbabilityForm::Deadline => "deadline",
                TimedProbabilityForm::BoundedWindow => "bounded-window",
                TimedProbabilityForm::ExpectedElapsed => "expected-elapsed",
                TimedProbabilityForm::ElapsedQuantile => "elapsed-quantile",
                TimedProbabilityForm::BoundedMeasure => "bounded-measure",
                TimedProbabilityForm::TimeWindowMeasure => "time-window-measure",
            })?;
            writer.name("route")?;
            writer.string(match timed.route {
                TimedProbabilityRoute::Digital => "digital",
                TimedProbabilityRoute::Region => "region",
            })?;
            writer.name("scale")?;
            writer.string(&timed.scale.to_string())?;
            writer.name("unit")?;
            writer.begin_array()?;
            writer.string("declared")?;
            fsl_foundation::node_wire::encode_node_key(&timed.unit, writer)?;
            writer.end_array()?;
            writer.end_object()?;
        }
        if let Some(reward) = &self.document.reward {
            writer.name("unit")?;
            self.text.unit(reward.unit.as_ref(), writer)?;
        }
        writer.end_object()?;
        if let Some(policy) = &self.document.policy {
            writer.name("policy")?;
            writer.begin_array()?;
            for (index, (key, choice)) in policy.iter().enumerate() {
                self.text.poll()?;
                writer.begin_object()?;
                writer.name("choice")?;
                let parsed = filament_canonical::read_bounded(
                    choice,
                    self.text.limits.bytes,
                    self.text.limits.storage_bytes,
                )
                .map_err(|_| Error::ReservationDenied {
                    requested: choice.len(),
                })?;
                parsed.encode_into(writer)?;
                writer.name("state")?;
                self.text.key(key, writer, index != 0)?;
                writer.end_object()?;
            }
            writer.end_array()?;
        }
        writer.name("ranking")?;
        writer.begin_array()?;
        for (key, rank) in &self.document.ranking {
            self.text.poll()?;
            writer.begin_object()?;
            writer.name("rank")?;
            writer.integer(i128::from(*rank))?;
            writer.name("state")?;
            self.text.key(key, writer, false)?;
            writer.end_object()?;
        }
        writer.end_array()?;
        writer.name("values")?;
        writer.begin_array()?;
        if self
            .document
            .values
            .windows(2)
            .any(|rows| rows[0].state >= rows[1].state)
            || self
                .positive_infinity_values
                .windows(2)
                .any(|keys| keys[0] >= keys[1])
        {
            return Err(Error::Serialize("noncanonical exact value rows".to_owned()));
        }
        let mut finite = self.document.values.iter().peekable();
        let mut infinite = self.positive_infinity_values.iter().peekable();
        while finite.peek().is_some() || infinite.peek().is_some() {
            match (finite.peek(), infinite.peek()) {
                (Some(row), Some(key)) if row.state == **key => {
                    return Err(Error::Serialize("duplicate exact value row".to_owned()));
                }
                (Some(row), Some(key)) if row.state < **key => {
                    self.value_row(&row.state, Some(&row.value), writer)?;
                    finite.next();
                }
                (Some(_), Some(key)) => {
                    self.value_row(key, None, writer)?;
                    infinite.next();
                }
                (Some(row), None) => {
                    self.value_row(&row.state, Some(&row.value), writer)?;
                    finite.next();
                }
                (None, Some(key)) => {
                    self.value_row(key, None, writer)?;
                    infinite.next();
                }
                (None, None) => break,
            }
        }
        writer.end_array()?;
        writer.end_object()
    }
}

fn encode(
    document: &ProbabilityCertificateDocument,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<Vec<u8>, ProbabilityDocumentError> {
    encode_profile(document, limits, cancel, false)
}

pub(super) fn encode_profile(
    document: &ProbabilityCertificateDocument,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    cyclic_mdp: bool,
) -> Result<Vec<u8>, ProbabilityDocumentError> {
    encode_fair_profile(document, limits, cancel, cyclic_mdp, false, &[], &[])
}

#[implements("FR-877-AC-14", "FR-877-AC-18")]
pub(super) fn encode_fair_profile(
    document: &ProbabilityCertificateDocument,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    cyclic_mdp: bool,
    fair_mdp: bool,
    fairness: &[super::fairness::Record],
    positive_infinity_values: &[ProbabilityProductKey],
) -> Result<Vec<u8>, ProbabilityDocumentError> {
    encode_role_profile(
        RoleProfileContext {
            document,
            limits,
            cancel,
            role: CertificateRole::Claim,
        },
        RoleProfileOptions {
            cyclic_mdp,
            fair_mdp,
            fairness,
            positive_infinity_values,
        },
    )
}

#[implements("FR-877-AC-14", "FR-877-AC-18")]
fn encode_role_profile(
    context: RoleProfileContext<'_>,
    options: RoleProfileOptions<'_>,
) -> Result<Vec<u8>, ProbabilityDocumentError> {
    let RoleProfileContext {
        document,
        limits,
        cancel,
        role,
    } = context;
    let RoleProfileOptions {
        cyclic_mdp,
        fair_mdp,
        fairness,
        positive_infinity_values,
    } = options;
    poll(cancel)?;
    if document.event.is_none() && !document.failures.is_empty() {
        return Err(ProbabilityDocumentError::Malformed);
    }
    if document.reward.is_some() && document.event.is_some() {
        return Err(ProbabilityDocumentError::Malformed);
    }
    if !positive_infinity_values.is_empty()
        && (document.reward.is_none() || document.timed.is_some() || fair_mdp)
    {
        return Err(ProbabilityDocumentError::MalformedMember("values"));
    }
    if positive_infinity_values
        .windows(2)
        .any(|pair| pair[0] >= pair[1])
        || positive_infinity_values.iter().any(|key| {
            document
                .values
                .binary_search_by(|row| row.state.cmp(key))
                .is_ok()
        })
    {
        return Err(ProbabilityDocumentError::MalformedMember("values"));
    }
    if (cyclic_mdp || document.cyclic_dtmc) && !document.failures.is_empty() {
        return Err(ProbabilityDocumentError::Malformed);
    }
    let rows = document
        .targets
        .len()
        .max(document.failures.len())
        .max(
            document
                .values
                .len()
                .saturating_add(positive_infinity_values.len()),
        )
        .max(document.ranking.len());
    if rows > limits.states {
        return Err(exceeded(
            ProbabilityDocumentLimit::States,
            limits.states as u64,
            rows as u64,
        ));
    }
    // A writer has no caller check: it renders under the document's own limits.
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let events = Events {
        document,
        positive_infinity_values,
        cyclic_mdp,
        fair_mdp,
        fairness,
        role,
        text: Text::new(
            limits,
            cancel,
            own_check.bounds(),
            own_check.storage().clone(),
        ),
    };
    encode_events(&events)
}

struct RoleProfileContext<'a> {
    document: &'a ProbabilityCertificateDocument,
    limits: ProbabilityDocumentLimits,
    cancel: &'a Cancel,
    role: CertificateRole,
}

struct RoleProfileOptions<'a> {
    cyclic_mdp: bool,
    fair_mdp: bool,
    fairness: &'a [super::fairness::Record],
    positive_infinity_values: &'a [ProbabilityProductKey],
}

fn encode_events(events: &Events<'_>) -> Result<Vec<u8>, ProbabilityDocumentError> {
    let limits = events.text.limits;
    let cancel = events.text.cancel;
    let admission = RefCell::new(Admission {
        used: 0,
        bound: limits.storage_bytes,
        cancel,
        stopped: None,
    });
    let result = encode_reserved(events, limits.bytes, &admission);
    if let Some(error) = events.text.stopped.borrow_mut().take() {
        return Err(error);
    }
    result
}

pub(super) fn encode_reserved(
    value: &impl Encode,
    bytes: u64,
    admission: &RefCell<Admission<'_>>,
) -> Result<Vec<u8>, ProbabilityDocumentError> {
    let result = encode_admitted(value, bytes, &mut Reserve(admission));
    if let Some(error) = admission.borrow_mut().take_stop() {
        return Err(error);
    }
    result.map_err(|error| match error {
        Error::Limit(limit) => {
            exceeded(ProbabilityDocumentLimit::Bytes, limit.bound, limit.required)
        }
        _ => ProbabilityDocumentError::Malformed,
    })
}

#[implements("FR-201-AC-9")]
pub(super) fn write(
    document: &ProbabilityCertificateDocument,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<Vec<u8>, ProbabilityDocumentError> {
    let bytes = encode(document, limits, cancel)?;
    read_probability_certificate(&bytes, limits, cancel)?;
    Ok(bytes)
}

#[implements("FR-877-AC-14", "FR-877-AC-18")]
pub(super) fn write_elapsed_quantile_subsystem(
    document: &ProbabilityCertificateDocument,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<Vec<u8>, ProbabilityDocumentError> {
    if !document
        .timed
        .as_ref()
        .is_some_and(|timed| timed.form == TimedProbabilityForm::ElapsedQuantile)
        || document.values.is_empty()
        || document.policy.is_some()
        || !document.ranking.is_empty()
    {
        return Err(ProbabilityDocumentError::ObjectiveMismatch);
    }
    let bytes = encode_role_profile(
        RoleProfileContext {
            document,
            limits,
            cancel,
            role: CertificateRole::Counterpart,
        },
        RoleProfileOptions {
            cyclic_mdp: false,
            fair_mdp: false,
            fairness: &[],
            positive_infinity_values: &[],
        },
    )?;
    read_probability_certificate(&bytes, limits, cancel)?;
    Ok(bytes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_replay_base::test_support::prelude::*;
    use ix_trace_rs::trace;

    #[trace("FR-201-AC-9", "FR-255-AC-1")]
    #[test]
    fn streamed_document_writer_preserves_canonical_bytes_with_bounded_working_storage() {
        let mut document = super::super::tests::document();
        let key = super::super::tests::large_key(65_536);
        document.targets = vec![key.clone()];
        document.values[0].state = key.clone();
        document.ranking[0].0 = key.clone();

        let cancel = Cancel::new();
        let fixture = FixtureContext::new();
        let generous = super::super::tests::limits();
        let expected_events = Events {
            document: &document,
            positive_infinity_values: &[],
            role: CertificateRole::Claim,
            cyclic_mdp: false,
            fair_mdp: false,
            fairness: &[],
            text: Text::new(
                generous,
                &cancel,
                fixture.bounds(),
                fixture.storage().clone(),
            ),
        };
        let expected = filament_canonical::to_vec(
            &expected_events,
            filament_canonical::Limits::new(generous.bytes),
        )
        .unwrap();
        let document_bytes = u64::try_from(expected.len()).expect("test document length fits u64");
        let storage_bytes = document_bytes.saturating_mul(2).saturating_add(64_000);
        assert!(
            storage_bytes < document_bytes.saturating_mul(3),
            "the working budget leaves less than one additional document-sized staging buffer"
        );

        let limits = ProbabilityDocumentLimits {
            storage_bytes,
            ..generous
        };
        let streamed_events = Events {
            document: &document,
            positive_infinity_values: &[],
            role: CertificateRole::Claim,
            cyclic_mdp: false,
            fair_mdp: false,
            fairness: &[],
            text: Text::new(limits, &cancel, fixture.bounds(), fixture.storage().clone()),
        };
        let actual = encode_events(&streamed_events).unwrap();

        assert_eq!(actual, expected, "streaming preserves canonical bytes");
    }

    #[trace("FR-201-AC-9", "FR-255-AC-1")]
    #[test]
    fn bounded_kernel_decimal_output_is_admitted_before_retaining_transport_text() {
        let document = super::super::tests::document();
        let cancel = Cancel::new();
        let fixture = FixtureContext::new();
        let integer = Integer::power_of_ten(10_000, fixture.bounds(), fixture.storage())
            .expect("large integer fixture is within test limits");
        for (bytes, storage_bytes) in [(3, 1_000_000), (1_000_000, 0)] {
            let events = Events {
                document: &document,
                positive_infinity_values: &[],
                role: CertificateRole::Claim,
                cyclic_mdp: false,
                fair_mdp: false,
                fairness: &[],
                text: Text {
                    limits: ProbabilityDocumentLimits {
                        bytes,
                        storage_bytes,
                        scalar_bits: 100_000,
                        ..super::super::tests::limits()
                    },
                    cancel: &cancel,
                    bounds: fixture.bounds(),
                    storage: fixture.storage().clone(),
                    stopped: RefCell::new(None),
                    texts: std::cell::Cell::new(0),
                },
            };
            let admission = RefCell::new(Admission {
                used: 0,
                bound: storage_bytes,
                cancel: &cancel,
                stopped: None,
            });
            let mut output = Vec::new();
            let mut reservation = Reserve(&admission);
            let mut writer = Writer::with_reservation(
                &mut output,
                filament_canonical::Limits::new(bytes),
                &mut reservation,
            );
            let error = events.text.integer(&integer, &mut writer).unwrap_err();
            assert_eq!(
                events.text.texts.get(),
                0,
                "oversized decimal transport was not retained"
            );
            if storage_bytes == 0 {
                assert!(
                    matches!(admission.borrow().stopped, Some(ProbabilityDocumentError::Limit { limit: ProbabilityDocumentLimit::StorageBytes, bound: 0, actual }) if actual > 0)
                );
            } else {
                assert!(matches!(
                    error,
                    Error::Limit(filament_canonical::LimitExceeded {
                        bound: 3,
                        required: 10_003,
                        ..
                    })
                ));
            }
        }
    }

    #[trace("FR-201-AC-9", "FR-255-AC-1")]
    #[test]
    fn decimal_transport_retention_is_observed_before_sink_refusal() {
        struct RefusingSink<'a>(&'a std::cell::Cell<usize>);
        impl Sink for RefusingSink<'_> {
            fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), Error> {
                self.0.set(self.0.get() + 1);
                Err(Error::ReservationDenied {
                    requested: bytes.len(),
                })
            }
        }
        let cancel = Cancel::new();
        let limits = super::super::tests::limits();
        let integer = fixture_integer_value(42);
        let fixture = FixtureContext::new();
        let text = Text::new(limits, &cancel, fixture.bounds(), fixture.storage().clone());
        let mut output = Vec::new();
        let mut writer = Writer::new(&mut output, filament_canonical::Limits::new(limits.bytes));
        text.integer(&integer, &mut writer).unwrap();
        assert_eq!(text.texts.get(), 1, "admitted decimal text was retained");
        assert_eq!(output, br#""42""#);

        let text = Text::new(limits, &cancel, fixture.bounds(), fixture.storage().clone());
        let calls = std::cell::Cell::new(0);
        let mut sink = RefusingSink(&calls);
        let mut writer = Writer::new(&mut sink, filament_canonical::Limits::new(limits.bytes));
        assert!(
            matches!(text.integer(&integer, &mut writer), Err(Error::ReservationDenied { requested }) if requested > 0)
        );
        assert_eq!(calls.get(), 1, "the actual sink refused its first write");
        assert_eq!(
            text.texts.get(),
            1,
            "decimal text existed before sink refusal"
        );
    }

    #[trace("FR-201-AC-9", "FR-255-AC-1")]
    #[test]
    fn writer_admits_bytes_and_storage_before_transport_text_and_preserves_exact_budget_output() {
        let mut document = super::super::tests::document();
        let key = super::super::tests::large_key(131_072);
        document.targets = vec![key.clone()];
        document.values[0].state = key.clone();
        document.ranking[0].0 = key.clone();
        let cancel = Cancel::new();
        let generous = super::super::tests::limits();
        let fixture = FixtureContext::new();
        let encoded_key = base64::encoded_len(key.as_bytes().len(), false).unwrap() as u64;
        // Refuse an array's second key before encoding it even when only its
        // separator, rather than a character of its payload, exceeds the cap.
        let cap = 1 + 2 * (encoded_key + 2);
        let events = Events {
            document: &document,
            positive_infinity_values: &[],
            role: CertificateRole::Claim,
            cyclic_mdp: false,
            fair_mdp: false,
            fairness: &[],
            text: Text {
                limits: ProbabilityDocumentLimits {
                    bytes: cap,
                    ..generous
                },
                cancel: &cancel,
                bounds: fixture.bounds(),
                storage: fixture.storage().clone(),
                stopped: RefCell::new(None),
                texts: std::cell::Cell::new(0),
            },
        };
        let mut output = Vec::new();
        let mut writer = Writer::new(&mut output, filament_canonical::Limits::new(cap));
        writer.begin_array().unwrap();
        events.text.key(&key, &mut writer, false).unwrap();
        assert!(
            matches!(events.text.key(&key, &mut writer, true), Err(Error::Limit(filament_canonical::LimitExceeded { required, .. })) if required == cap + 1)
        );
        assert_eq!(
            events.text.texts.get(),
            1,
            "the rejected second transport string was never encoded"
        );
        for (bytes, storage_bytes, expected) in [
            (0, generous.storage_bytes, ProbabilityDocumentLimit::Bytes),
            (
                encoded_key - 1,
                generous.storage_bytes,
                ProbabilityDocumentLimit::Bytes,
            ),
            (generous.bytes, 0, ProbabilityDocumentLimit::StorageBytes),
            (
                generous.bytes,
                encoded_key - 1,
                ProbabilityDocumentLimit::StorageBytes,
            ),
        ] {
            let events = Events {
                document: &document,
                positive_infinity_values: &[],
                role: CertificateRole::Claim,
                cyclic_mdp: false,
                fair_mdp: false,
                fairness: &[],
                text: Text {
                    limits: ProbabilityDocumentLimits {
                        bytes,
                        storage_bytes,
                        ..generous
                    },
                    cancel: &cancel,
                    bounds: fixture.bounds(),
                    storage: fixture.storage().clone(),
                    stopped: RefCell::new(None),
                    texts: std::cell::Cell::new(0),
                },
            };
            let error = encode_events(&events).unwrap_err();
            assert!(
                matches!(error, ProbabilityDocumentError::Limit { limit, bound, actual } if limit == expected && bound == if expected == ProbabilityDocumentLimit::Bytes { bytes } else { storage_bytes } && actual > bound),
                "{error:?}"
            );
            assert_eq!(
                events.text.texts.get(),
                0,
                "no base64 or decimal text was materialized before admission: {error:?}"
            );
        }
        let expected = write(&document, generous, &cancel).unwrap();
        let mut exact = ProbabilityDocumentLimits {
            bytes: expected.len() as u64,
            storage_bytes: 0,
            ..generous
        };
        loop {
            match write(&document, exact, &cancel) {
                Err(ProbabilityDocumentError::Limit {
                    limit: ProbabilityDocumentLimit::StorageBytes,
                    actual,
                    ..
                }) => exact.storage_bytes = actual,
                Ok(actual) => {
                    assert_eq!(actual, expected);
                    break;
                }
                other => panic!(
                    "exact byte budget changed output or exhausted another setting: {other:?}"
                ),
            }
        }
        assert!(matches!(
            write(
                &document,
                ProbabilityDocumentLimits {
                    bytes: exact.bytes - 1,
                    ..exact
                },
                &cancel
            ),
            Err(ProbabilityDocumentError::Limit {
                limit: ProbabilityDocumentLimit::Bytes,
                ..
            })
        ));
        assert!(matches!(
            write(
                &document,
                ProbabilityDocumentLimits {
                    storage_bytes: exact.storage_bytes - 1,
                    ..exact
                },
                &cancel
            ),
            Err(ProbabilityDocumentError::Limit {
                limit: ProbabilityDocumentLimit::StorageBytes,
                ..
            })
        ));
    }
}
