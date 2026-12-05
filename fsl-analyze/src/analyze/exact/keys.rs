// SPDX-License-Identifier: AGPL-3.0-or-later
//! The producer's own FR-196 untimed product-key encoders.
//!
//! FR-196 "Canonical probability product key" fixes the key of an untimed
//! state to the RFC 8785 octets of
//! `["filament.probability-product-key/v1",binding,null,null,["filament.simulation.state-key/v1",model_form],monitor,null,null]`,
//! with `monitor` either null (an unbounded form) or `["formula",automaton_key]`.
//! The checker encodes the same key with its own code; the two sides share
//! the `ProbabilityProductKey` and `AutomatonStateKey` data types and the
//! trusted-base codec and reference encoder (B-3, B-6), never an encoder
//! function (FR-1051 P-2). The tests below pin the octets with vectors
//! written from the FR-196 text.

use std::cell::RefCell;

use filament_canonical::{Document, Encode, NodeRef, Reservation, ReservationDenied, Sink, Writer};
use filament_exact::{Cancel, CancelCause, ObjectReference};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::automaton::AutomatonStateKey;
use fsl_eval::simulation::model::{ModelKeyBudget, ModelKeyError};
use fsl_eval::simulation::EncodingRefusal;
use fsl_replay::{
    ProbabilityDocumentError, ProbabilityDocumentIoLimits, ProbabilityDocumentLimit,
    ProbabilityProductKey,
};
use ix_trace_rs::implements;

const PRODUCT_KEY: &str = "filament.probability-product-key/v1";
const STATE_KEY: &str = "filament.simulation.state-key/v1";
const FORMULA: &str = "formula";

/// The key of an untimed model state with no claim control, under the
/// certificate's byte and working-storage limits.
///
/// # Errors
/// Malformed or noncanonical model bytes, the exhausted byte or storage
/// ceiling, or the cancellation cause; no partial key is returned.
#[implements("FR-196-AC-6", "FR-196-AC-9")]
pub(super) fn model_state_key(
    binding: Option<&ObjectReference>,
    model_bytes: &[u8],
    limits: ProbabilityDocumentIoLimits,
    cancel: &Cancel,
) -> Result<ProbabilityProductKey, ProbabilityDocumentError> {
    limited_key(binding, model_bytes, None, limits, cancel)
}

/// The key of an untimed model state read by a bounded formula monitor,
/// under the certificate's byte and working-storage limits.
///
/// # Errors
/// As [`model_state_key`], and for malformed or noncanonical monitor bytes.
#[implements("FR-196-AC-6", "FR-196-AC-9")]
pub(super) fn formula_state_key(
    binding: Option<&ObjectReference>,
    model_bytes: &[u8],
    monitor: &AutomatonStateKey,
    limits: ProbabilityDocumentIoLimits,
    cancel: &Cancel,
) -> Result<ProbabilityProductKey, ProbabilityDocumentError> {
    limited_key(binding, model_bytes, Some(monitor), limits, cancel)
}

/// [`model_state_key`] under the identity byte policy and the caller's
/// cumulative work and storage budget.
///
/// # Errors
/// The caller's denial, cancellation, or the identity byte or allocator
/// refusal, in the model owner's vocabulary.
#[implements("FR-196-AC-6", "FR-196-AC-9")]
pub(super) fn model_state_key_with_budget(
    binding: Option<&ObjectReference>,
    model_bytes: &[u8],
    identity: IdentityLimits,
    budget: &mut dyn ModelKeyBudget,
    cancel: &Cancel,
) -> Result<ProbabilityProductKey, ModelKeyError> {
    budgeted_key(binding, model_bytes, None, identity, budget, cancel)
}

/// [`formula_state_key`] under the identity byte policy and the caller's
/// cumulative work and storage budget.
///
/// # Errors
/// As [`model_state_key_with_budget`], and for noncanonical monitor bytes.
#[implements("FR-196-AC-6", "FR-196-AC-9")]
pub(super) fn formula_state_key_with_budget(
    binding: Option<&ObjectReference>,
    model_bytes: &[u8],
    monitor: &AutomatonStateKey,
    identity: IdentityLimits,
    budget: &mut dyn ModelKeyBudget,
    cancel: &Cancel,
) -> Result<ProbabilityProductKey, ModelKeyError> {
    budgeted_key(
        binding,
        model_bytes,
        Some(monitor),
        identity,
        budget,
        cancel,
    )
}

/// The key of an untimed model state of an `on each` instance's phase
/// graph: FR-196's `instance` member the instance's written reference and
/// its `activation` member the phase, `"waiting"` or `"active"` (FR-875
/// "Instances").
///
/// # Errors
/// As [`model_state_key`].
#[cfg(feature = "test-support")]
#[implements("FR-196-AC-6", "FR-196-AC-9")]
pub(super) fn on_each_state_key(
    binding: Option<&ObjectReference>,
    instance: &ObjectReference,
    active: bool,
    model_bytes: &[u8],
    limits: ProbabilityDocumentIoLimits,
    cancel: &Cancel,
) -> Result<ProbabilityProductKey, ProbabilityDocumentError> {
    let phase = if active { "active" } else { "waiting" };
    activated_key(
        binding,
        Some((instance, phase)),
        model_bytes,
        limits,
        cancel,
    )
}

/// The eight members of an untimed key, in FR-196 order.
struct UntimedKey<'a> {
    binding: Option<&'a ObjectReference>,
    /// An `on each` key's instance and activation phase.
    activation: Option<(&'a ObjectReference, &'static str)>,
    model: NodeRef<'a>,
    monitor: Option<NodeRef<'a>>,
}

impl Encode for UntimedKey<'_> {
    fn encode_into<S: Sink + ?Sized>(
        &self,
        out: &mut Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        out.begin_array()?;
        out.string(PRODUCT_KEY)?;
        if let Some(binding) = self.binding {
            fsl_eval::simulation::model::encode_reference(binding, out)?;
        } else {
            out.null()?;
        }
        // instance and activation: null for an `on origin` claim.
        if let Some((instance, phase)) = self.activation {
            fsl_eval::simulation::model::encode_reference(instance, out)?;
            out.string(phase)?;
        } else {
            out.null()?;
            out.null()?;
        }
        out.begin_array()?;
        out.string(STATE_KEY)?;
        self.model.encode_into(out)?;
        out.end_array()?;
        if let Some(monitor) = self.monitor {
            out.begin_array()?;
            out.string(FORMULA)?;
            monitor.encode_into(out)?;
            out.end_array()?;
        } else {
            out.null()?;
        }
        // accumulator and pending: an untimed key has neither.
        out.null()?;
        out.null()?;
        out.end_array()
    }
}

fn cancelled(cancel: &Cancel) -> Option<CancelCause> {
    if let Some(cause) = cancel.tripped() {
        return Some(cause);
    }
    cancel.poll();
    cancel.tripped()
}

/// Encode `value`, charging staging and output bytes to `reservation`.
pub(super) fn encode_charged(
    value: &impl Encode,
    max_bytes: u64,
    reservation: &mut dyn Reservation,
) -> Result<Vec<u8>, filament_canonical::Error> {
    let charge = RefCell::new(reservation);
    struct Staging<'a, 'b>(&'a RefCell<&'b mut dyn Reservation>);
    impl Reservation for Staging<'_, '_> {
        fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
            self.0.borrow_mut().reserve(bytes)
        }
    }
    struct Output<'a, 'b> {
        bytes: Vec<u8>,
        charge: &'a RefCell<&'b mut dyn Reservation>,
    }
    impl Sink for Output<'_, '_> {
        fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), filament_canonical::Error> {
            self.charge.borrow_mut().reserve(bytes.len()).map_err(|_| {
                filament_canonical::Error::ReservationDenied {
                    requested: bytes.len(),
                }
            })?;
            self.bytes.try_reserve_exact(bytes.len()).map_err(|_| {
                filament_canonical::Error::Allocation {
                    requested: bytes.len(),
                }
            })?;
            self.bytes.extend_from_slice(bytes);
            Ok(())
        }
    }
    let mut output = Output {
        bytes: Vec::new(),
        charge: &charge,
    };
    filament_canonical::encode_with_reservation(
        &mut output,
        value,
        filament_canonical::Limits::new(max_bytes),
        &mut Staging(&charge),
    )?;
    Ok(output.bytes)
}

// ---- certificate byte and working-storage limits ----

/// Working storage charged against `ProbabilityDocumentIoLimits::storage_bytes`.
struct Storage<'c> {
    used: u64,
    bound: u64,
    cancel: &'c Cancel,
    stop: Option<ProbabilityDocumentError>,
}

impl Reservation for Storage<'_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        if let Some(cause) = cancelled(self.cancel) {
            self.stop = Some(ProbabilityDocumentError::Cancelled(cause));
            return Err(ReservationDenied);
        }
        let after = self.used.saturating_add(bytes as u64);
        if after > self.bound {
            self.stop = Some(ProbabilityDocumentError::Limit {
                limit: ProbabilityDocumentLimit::StorageBytes,
                bound: self.bound,
                actual: after,
            });
            return Err(ReservationDenied);
        }
        self.used = after;
        Ok(())
    }
}

fn bytes_limit(bound: u64, actual: u64) -> ProbabilityDocumentError {
    ProbabilityDocumentError::Limit {
        limit: ProbabilityDocumentLimit::Bytes,
        bound,
        actual,
    }
}

fn limited_encode(
    value: &impl Encode,
    max_bytes: u64,
    storage: &mut Storage<'_>,
) -> Result<Vec<u8>, ProbabilityDocumentError> {
    let result = encode_charged(value, max_bytes, storage);
    if let Some(stop) = storage.stop.take() {
        return Err(stop);
    }
    result.map_err(|error| match error {
        filament_canonical::Error::Limit(limit) => bytes_limit(limit.bound, limit.required),
        _ => ProbabilityDocumentError::Malformed,
    })
}

/// Parse `bytes` and require them to be their own canonical encoding.
fn limited_parse(
    bytes: &[u8],
    max_bytes: u64,
    storage: &mut Storage<'_>,
) -> Result<Document, ProbabilityDocumentError> {
    let parsed = filament_canonical::read_with_reservation(bytes, max_bytes, storage);
    if let Some(stop) = storage.stop.take() {
        return Err(stop);
    }
    let document = parsed.map_err(|error| match error {
        filament_canonical::ReadError::Limit(limit) => bytes_limit(limit.bound, limit.required),
        _ => ProbabilityDocumentError::Malformed,
    })?;
    if limited_encode(&document, max_bytes, storage)? != bytes {
        return Err(ProbabilityDocumentError::Noncanonical);
    }
    Ok(document)
}

#[cfg(feature = "test-support")]
fn activated_key(
    binding: Option<&ObjectReference>,
    activation: Option<(&ObjectReference, &'static str)>,
    model_bytes: &[u8],
    limits: ProbabilityDocumentIoLimits,
    cancel: &Cancel,
) -> Result<ProbabilityProductKey, ProbabilityDocumentError> {
    if let Some(cause) = cancelled(cancel) {
        return Err(ProbabilityDocumentError::Cancelled(cause));
    }
    let mut storage = Storage {
        used: 0,
        bound: limits.storage_bytes,
        cancel,
        stop: None,
    };
    let model = limited_parse(model_bytes, limits.bytes, &mut storage)?;
    let key = UntimedKey {
        binding,
        activation,
        model: model.root(),
        monitor: None,
    };
    let bytes = limited_encode(&key, limits.bytes, &mut storage)?;
    if let Some(cause) = cancelled(cancel) {
        return Err(ProbabilityDocumentError::Cancelled(cause));
    }
    Ok(ProbabilityProductKey::from_canonical_bytes(bytes))
}

fn limited_key(
    binding: Option<&ObjectReference>,
    model_bytes: &[u8],
    monitor: Option<&AutomatonStateKey>,
    limits: ProbabilityDocumentIoLimits,
    cancel: &Cancel,
) -> Result<ProbabilityProductKey, ProbabilityDocumentError> {
    if let Some(cause) = cancelled(cancel) {
        return Err(ProbabilityDocumentError::Cancelled(cause));
    }
    let mut storage = Storage {
        used: 0,
        bound: limits.storage_bytes,
        cancel,
        stop: None,
    };
    let model = limited_parse(model_bytes, limits.bytes, &mut storage)?;
    let monitor = match monitor {
        Some(monitor) => Some(limited_parse(
            monitor.as_bytes(),
            limits.bytes,
            &mut storage,
        )?),
        None => None,
    };
    let key = UntimedKey {
        binding,
        activation: None,
        model: model.root(),
        monitor: monitor.as_ref().map(Document::root),
    };
    let bytes = limited_encode(&key, limits.bytes, &mut storage)?;
    if let Some(cause) = cancelled(cancel) {
        return Err(ProbabilityDocumentError::Cancelled(cause));
    }
    Ok(ProbabilityProductKey::from_canonical_bytes(bytes))
}

// ---- identity byte policy and caller budget ----

struct Charge<'a>(&'a mut dyn ModelKeyBudget);

impl Reservation for Charge<'_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.0.reserve(bytes).map_err(|_| ReservationDenied)
    }
}

fn identity_limit(identity: IdentityLimits, required: u64) -> ModelKeyError {
    ModelKeyError::Encoding(EncodingRefusal::Limit(
        fsl_foundation::diagnostic::LimitExceeded::new(
            fsl_foundation::Setting::IdentityInputBytes,
            identity.input_bytes,
            u128::from(required),
        ),
    ))
}

fn budgeted_encode(
    value: &impl Encode,
    identity: IdentityLimits,
    budget: &mut dyn ModelKeyBudget,
) -> Result<Vec<u8>, ModelKeyError> {
    encode_charged(value, identity.input_bytes, &mut Charge(budget)).map_err(|error| match error {
        filament_canonical::Error::ReservationDenied { .. } => ModelKeyError::Denied,
        other => ModelKeyError::Encoding(EncodingRefusal::of(&other, identity)),
    })
}

/// Charge `bytes`'s work, parse them, and require their canonical encoding.
fn budgeted_parse(
    bytes: &[u8],
    work: u64,
    what: &'static str,
    identity: IdentityLimits,
    budget: &mut dyn ModelKeyBudget,
) -> Result<Document, ModelKeyError> {
    budget.work(work).map_err(|_| ModelKeyError::Denied)?;
    let document =
        filament_canonical::read_with_reservation(bytes, identity.input_bytes, &mut Charge(budget))
            .map_err(|error| match error {
                filament_canonical::ReadError::ReservationDenied { .. } => ModelKeyError::Denied,
                filament_canonical::ReadError::Allocation { requested } => {
                    ModelKeyError::Encoding(EncodingRefusal::Allocation { requested })
                }
                filament_canonical::ReadError::Limit(limit) => {
                    identity_limit(identity, limit.required)
                }
                other => ModelKeyError::Encoding(EncodingRefusal::NoEncoding(other.to_string())),
            })?;
    if budgeted_encode(&document, identity, budget)? != bytes {
        return Err(ModelKeyError::Unsupported(what));
    }
    Ok(document)
}

fn budgeted_key(
    binding: Option<&ObjectReference>,
    model_bytes: &[u8],
    monitor: Option<&AutomatonStateKey>,
    identity: IdentityLimits,
    budget: &mut dyn ModelKeyBudget,
    cancel: &Cancel,
) -> Result<ProbabilityProductKey, ModelKeyError> {
    if let Some(cause) = cancelled(cancel) {
        return Err(ModelKeyError::Cancelled(cause));
    }
    let work = u64::try_from(model_bytes.len())
        .map_err(|_| ModelKeyError::SizeOverflow)?
        .saturating_add(1);
    let model = budgeted_parse(
        model_bytes,
        work,
        "canonical raw model identity",
        identity,
        budget,
    )?;
    let monitor = match monitor {
        Some(monitor) => Some(budgeted_parse(
            monitor.as_bytes(),
            u64::try_from(monitor.as_bytes().len()).unwrap_or(u64::MAX),
            "canonical formula monitor identity",
            identity,
            budget,
        )?),
        None => None,
    };
    let key = UntimedKey {
        binding,
        activation: None,
        model: model.root(),
        monitor: monitor.as_ref().map(Document::root),
    };
    let bytes = budgeted_encode(&key, identity, budget)?;
    if let Some(cause) = cancelled(cancel) {
        return Err(ModelKeyError::Cancelled(cause));
    }
    Ok(ProbabilityProductKey::from_canonical_bytes(bytes))
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    /// A bare FR-101 simulation-state form: the seven parts and the type tag,
    /// members in RFC 8785 order.
    const MODEL: &str = r#"{"bounds":[],"control":[],"memory":[],"observations":[],"queues":[],"roles":[],"semantic":[],"type":"simulation-state"}"#;
    /// An FR-338 automaton state key: domain, four-part context, state.
    const MONITOR: &str = r#"["filament.automaton-state-key/v1",["c0","c1","c2","c3"],[0]]"#;

    /// FR-196's untimed key with no binding and no monitor, written out.
    fn unbound_model_vector() -> String {
        format!(
            r#"["filament.probability-product-key/v1",null,null,null,["filament.simulation.state-key/v1",{MODEL}],null,null,null]"#
        )
    }

    /// FR-196's untimed key with a formula monitor and no binding.
    fn unbound_formula_vector() -> String {
        format!(
            r#"["filament.probability-product-key/v1",null,null,null,["filament.simulation.state-key/v1",{MODEL}],["formula",{MONITOR}],null,null]"#
        )
    }

    fn binding() -> ObjectReference {
        ObjectReference::new(
            crate::test_ids::universe_id([1]),
            crate::test_ids::effective_id([2]),
            filament_exact::ObjectId::new("c").expect("a key"),
        )
    }

    /// The key with `binding` as its second member; the triple's own octets
    /// are B-6's FR-181 reference encoding.
    fn bound_vector(reference: &ObjectReference, monitor: Option<&str>) -> String {
        let triple =
            fsl_eval::simulation::model::reference_canonical_text(reference).expect("a triple");
        let monitor = monitor.map_or("null".to_owned(), |key| format!(r#"["formula",{key}]"#));
        format!(
            r#"["filament.probability-product-key/v1",{triple},null,null,["filament.simulation.state-key/v1",{MODEL}],{monitor},null,null]"#
        )
    }

    fn monitor() -> AutomatonStateKey {
        AutomatonStateKey::imported(MONITOR.as_bytes().to_vec())
    }

    /// An unlimited caller budget.
    struct Open;
    impl filament_exact::Reservation for Open {
        fn reserve(&mut self, _: usize) -> Result<(), filament_exact::ReservationDenied> {
            Ok(())
        }
    }
    impl filament_exact::IntegerDecimalBudget for Open {
        fn work(&mut self, _: u64) -> Result<(), filament_exact::ReservationDenied> {
            Ok(())
        }
    }
    impl ModelKeyBudget for Open {
        fn integer(
            &mut self,
            _: &filament_exact::Integer,
        ) -> Result<(), filament_exact::ReservationDenied> {
            Ok(())
        }
    }

    /// A budget that denies all work.
    struct Closed;
    impl filament_exact::Reservation for Closed {
        fn reserve(&mut self, _: usize) -> Result<(), filament_exact::ReservationDenied> {
            Err(filament_exact::ReservationDenied)
        }
    }
    impl filament_exact::IntegerDecimalBudget for Closed {
        fn work(&mut self, _: u64) -> Result<(), filament_exact::ReservationDenied> {
            Err(filament_exact::ReservationDenied)
        }
    }
    impl ModelKeyBudget for Closed {
        fn integer(
            &mut self,
            _: &filament_exact::Integer,
        ) -> Result<(), filament_exact::ReservationDenied> {
            Err(filament_exact::ReservationDenied)
        }
    }

    fn limits() -> ProbabilityDocumentIoLimits {
        ProbabilityDocumentIoLimits::default()
    }

    #[trace("FR-196-AC-6")]
    #[test]
    fn untimed_model_key_is_the_fr196_eight_member_array() {
        let cancel = Cancel::new();
        let expected = unbound_model_vector();
        let limited = model_state_key(None, MODEL.as_bytes(), limits(), &cancel).unwrap();
        assert_eq!(limited.as_bytes(), expected.as_bytes());
        let budgeted = model_state_key_with_budget(
            None,
            MODEL.as_bytes(),
            IdentityLimits::default(),
            &mut Open,
            &cancel,
        )
        .unwrap();
        assert_eq!(budgeted.as_bytes(), expected.as_bytes());
    }

    /// A real FR-101 model form (the `Link` fixture's initial state) is
    /// embedded once, byte for byte, inside the state-key envelope.
    #[trace("FR-196-AC-6")]
    #[test]
    fn real_model_form_is_embedded_byte_for_byte() {
        let model: &[u8] = include_bytes!(
            "../../../../tools/fsl-probability-check/tests/fixtures/link.model-key-0.json"
        );
        let mut expected = br#"["filament.probability-product-key/v1",null,null,null,["filament.simulation.state-key/v1","#.to_vec();
        expected.extend_from_slice(model);
        expected.extend_from_slice(b"],null,null,null]");
        let cancel = Cancel::new();
        let key = model_state_key(None, model, limits(), &cancel).unwrap();
        assert_eq!(key.as_bytes(), expected.as_slice());
    }

    #[trace("FR-196-AC-6")]
    #[test]
    fn untimed_formula_key_embeds_the_parsed_monitor_key() {
        let cancel = Cancel::new();
        let expected = unbound_formula_vector();
        let limited =
            formula_state_key(None, MODEL.as_bytes(), &monitor(), limits(), &cancel).unwrap();
        assert_eq!(limited.as_bytes(), expected.as_bytes());
        let budgeted = formula_state_key_with_budget(
            None,
            MODEL.as_bytes(),
            &monitor(),
            IdentityLimits::default(),
            &mut Open,
            &cancel,
        )
        .unwrap();
        assert_eq!(budgeted.as_bytes(), expected.as_bytes());
    }

    #[trace("FR-196-AC-6", "FR-196-AC-10")]
    #[test]
    fn binding_is_the_second_member_and_changes_the_key() {
        let cancel = Cancel::new();
        let reference = binding();
        let bound = model_state_key(Some(&reference), MODEL.as_bytes(), limits(), &cancel).unwrap();
        assert_eq!(bound.as_bytes(), bound_vector(&reference, None).as_bytes());
        let other = ObjectReference::new(
            crate::test_ids::universe_id([1]),
            crate::test_ids::effective_id([2]),
            filament_exact::ObjectId::new("d").expect("a key"),
        );
        let rebound = model_state_key(Some(&other), MODEL.as_bytes(), limits(), &cancel).unwrap();
        assert_ne!(bound, rebound);
        let formula = formula_state_key_with_budget(
            Some(&reference),
            MODEL.as_bytes(),
            &monitor(),
            IdentityLimits::default(),
            &mut Open,
            &cancel,
        )
        .unwrap();
        assert_eq!(
            formula.as_bytes(),
            bound_vector(&reference, Some(MONITOR)).as_bytes()
        );
    }

    #[trace("FR-196-AC-9")]
    #[test]
    fn noncanonical_inputs_and_exhausted_limits_give_no_key() {
        let cancel = Cancel::new();
        let spaced = MODEL.replace(',', ", ");
        assert!(matches!(
            model_state_key(None, spaced.as_bytes(), limits(), &cancel),
            Err(ProbabilityDocumentError::Noncanonical)
        ));
        assert!(matches!(
            model_state_key_with_budget(
                None,
                spaced.as_bytes(),
                IdentityLimits::default(),
                &mut Open,
                &cancel,
            ),
            Err(ModelKeyError::Unsupported("canonical raw model identity"))
        ));
        let spaced_monitor = AutomatonStateKey::imported(MONITOR.replace(',', ", ").into_bytes());
        assert!(matches!(
            formula_state_key(None, MODEL.as_bytes(), &spaced_monitor, limits(), &cancel),
            Err(ProbabilityDocumentError::Noncanonical)
        ));
        assert!(matches!(
            model_state_key(
                None,
                MODEL.as_bytes(),
                ProbabilityDocumentIoLimits {
                    storage_bytes: 0,
                    ..limits()
                },
                &cancel,
            ),
            Err(ProbabilityDocumentError::Limit {
                limit: ProbabilityDocumentLimit::StorageBytes,
                bound: 0,
                ..
            })
        ));
        let whole = unbound_model_vector().len() as u64;
        assert!(matches!(
            model_state_key(
                None,
                MODEL.as_bytes(),
                ProbabilityDocumentIoLimits {
                    bytes: whole - 1,
                    ..limits()
                },
                &cancel,
            ),
            Err(ProbabilityDocumentError::Limit {
                limit: ProbabilityDocumentLimit::Bytes,
                ..
            })
        ));
        assert_eq!(
            model_state_key(
                None,
                MODEL.as_bytes(),
                ProbabilityDocumentIoLimits {
                    bytes: whole,
                    ..limits()
                },
                &cancel,
            )
            .unwrap()
            .as_bytes(),
            unbound_model_vector().as_bytes()
        );
        assert!(matches!(
            model_state_key_with_budget(
                None,
                MODEL.as_bytes(),
                IdentityLimits::default(),
                &mut Closed,
                &cancel,
            ),
            Err(ModelKeyError::Denied)
        ));
        let stopped = Cancel::new();
        stopped.cancel(CancelCause::Deadline);
        assert!(matches!(
            model_state_key(None, MODEL.as_bytes(), limits(), &stopped),
            Err(ProbabilityDocumentError::Cancelled(_))
        ));
        assert!(matches!(
            formula_state_key_with_budget(
                None,
                MODEL.as_bytes(),
                &monitor(),
                IdentityLimits::default(),
                &mut Open,
                &stopped,
            ),
            Err(ModelKeyError::Cancelled(_))
        ));
    }

    /// The checker encodes the same octets with its own code. This compares
    /// the two only here; neither side calls the other.
    #[trace("FR-196-AC-6")]
    #[test]
    fn producer_and_checker_keys_are_equal_octets() {
        let cancel = Cancel::new();
        let reference = binding();
        for binding in [None, Some(&reference)] {
            assert_eq!(
                model_state_key(binding, MODEL.as_bytes(), limits(), &cancel).unwrap(),
                ProbabilityProductKey::for_model_state_with_limits(
                    binding,
                    MODEL.as_bytes(),
                    limits(),
                    &cancel,
                )
                .unwrap()
            );
            assert_eq!(
                formula_state_key(binding, MODEL.as_bytes(), &monitor(), limits(), &cancel)
                    .unwrap(),
                ProbabilityProductKey::for_formula_state(
                    binding,
                    MODEL.as_bytes(),
                    &monitor(),
                    limits(),
                    &cancel,
                )
                .unwrap()
            );
            assert_eq!(
                model_state_key_with_budget(
                    binding,
                    MODEL.as_bytes(),
                    IdentityLimits::default(),
                    &mut Open,
                    &cancel,
                )
                .unwrap(),
                ProbabilityProductKey::for_model_state_with_budget(
                    binding,
                    MODEL.as_bytes(),
                    IdentityLimits::default(),
                    &mut Open,
                    &cancel,
                )
                .unwrap()
            );
            assert_eq!(
                formula_state_key_with_budget(
                    binding,
                    MODEL.as_bytes(),
                    &monitor(),
                    IdentityLimits::default(),
                    &mut Open,
                    &cancel,
                )
                .unwrap(),
                ProbabilityProductKey::for_formula_state_with_budget(
                    binding,
                    MODEL.as_bytes(),
                    &monitor(),
                    IdentityLimits::default(),
                    &mut Open,
                    &cancel,
                )
                .unwrap()
            );
        }
    }
}
