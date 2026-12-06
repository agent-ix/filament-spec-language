// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-196 embeds the parsed model and monitor keys, not their transports.

use super::*;
use filament_canonical::{Encode, Node, NodeRef, Sink, Writer};
use ix_trace_rs::implements;
use std::cell::RefCell;

mod delay;
pub use delay::digital_probability_product_key_with_delay;

const WINDOW_DELAY_WEIGHT: &str = "delay";

/// Replace only the original pending slot; all other native slots are borrowed.
struct PendingMember<'a> {
    key: NodeRef<'a>,
    pending: NodeRef<'a>,
}

impl Encode for PendingMember<'_> {
    #[implements("FR-196-AC-25", "FR-196-AC-28")]
    fn encode_into<S: Sink + ?Sized>(
        &self,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        let Node::Array(parts) = self.key.node() else {
            return Err(filament_canonical::Error::Serialize(
                "a key is an array".into(),
            ));
        };
        writer.begin_array()?;
        for (index, part) in parts.enumerate() {
            if index == 7 {
                self.pending.encode_into(writer)?;
            } else {
                part.encode_into(writer)?;
            }
        }
        writer.end_array()
    }
}

/// Attach the original complete drawn payload through the native key owner.
#[implements("FR-196-AC-25", "FR-196-AC-28", "FSpec-FR-725-AC-14")]
pub(crate) fn pending_product_key_with_budget(
    key: &ProbabilityProductKey,
    pending: &[u8],
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    budget: &mut dyn fsl_eval::simulation::model::ModelKeyBudget,
    cancel: &Cancel,
) -> Result<ProbabilityProductKey, fsl_eval::simulation::model::ModelKeyError> {
    use fsl_eval::simulation::model::ModelKeyError;
    // The original Schedule reader validates the complete drawn alternative,
    // including an empty public draw and opaque nonrandom arguments.
    crate::Schedule::read_pending_with_budget(pending, identity, budget, cancel)?;
    let scope = ModelKeyScope::new(identity, budget, cancel);
    let parsed = scope.read(key.as_bytes())?;
    let Node::Array(parts) = parsed.root().node() else {
        return Err(ModelKeyError::Unsupported("complete pending source key"));
    };
    if (parts.len() != 8 && parts.len() != 9)
        || !matches!(
            parts.clone().next().map(|part| part.node()),
            Some(Node::String("filament.probability-product-key/v1"))
        )
    {
        return Err(ModelKeyError::Unsupported("complete pending source key"));
    }
    let mut original = scope.vector(parts.len())?;
    original.extend(parts);
    admit_parts(&original, true)
        .map_err(|_| ModelKeyError::Unsupported("ordinary pending source key"))?;
    let drawn = scope.read(pending)?;
    scope
        .encode(&PendingMember {
            key: parsed.root(),
            pending: drawn.root(),
        })
        .map(ProbabilityProductKey::from_canonical_bytes)
}

/// Encode the reset owner’s root component without widening source-key admission.
struct ResetRoot<'a> {
    key: NodeRef<'a>,
    root: Option<u32>,
}

impl Encode for ResetRoot<'_> {
    fn encode_into<S: Sink + ?Sized>(
        &self,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        let Node::Array(parts) = self.key.node() else {
            return Err(filament_canonical::Error::Serialize(
                "a key is an array".into(),
            ));
        };
        writer.begin_array()?;
        for part in parts.take(8) {
            part.encode_into(writer)?;
        }
        if let Some(root) = self.root {
            u64::from(root).encode_into(writer)?;
        }
        writer.end_array()
    }
}

#[implements("FR-196-AC-18", "FR-196-AC-28", "FSpec-FR-412-AC-41")]
pub(crate) fn reset_product_key_with_budget(
    key: &ProbabilityProductKey,
    root: u32,
    root_count: usize,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    budget: &mut dyn fsl_eval::simulation::model::ModelKeyBudget,
    cancel: &Cancel,
) -> Result<ProbabilityProductKey, fsl_eval::simulation::model::ModelKeyError> {
    use fsl_eval::simulation::model::ModelKeyError;
    if root_count == 0 || usize::try_from(root).map_or(true, |root| root >= root_count) {
        return Err(ModelKeyError::Unsupported("reset initial root"));
    }
    let scope = ModelKeyScope::new(identity, budget, cancel);
    let parsed = scope.read(key.as_bytes())?;
    let Node::Array(parts) = parsed.root().node() else {
        return Err(ModelKeyError::Unsupported("complete reset source key"));
    };
    if parts.len() != 8
        || !matches!(
            parts.clone().next().map(|part| part.node()),
            Some(Node::String("filament.probability-product-key/v1"))
        )
    {
        return Err(ModelKeyError::Unsupported("complete reset source key"));
    }
    scope
        .encode(&ResetRoot {
            key: parsed.root(),
            root: (root_count > 1).then_some(root),
        })
        .map(ProbabilityProductKey::from_canonical_bytes)
}

/// Read a reset-role key and return its original ordinary key and root.
/// Validation of the ordinary source representation stays with its owner.
#[implements(
    "FR-196-AC-18",
    "FR-196-AC-28",
    "FSpec-FR-412-AC-40",
    "FSpec-FR-412-AC-41"
)]
pub(in crate::probability_certificate) fn reset_source_key_with_scope(
    key: &ProbabilityProductKey,
    root_count: usize,
    scope: &ModelKeyScope<'_>,
) -> Result<(ProbabilityProductKey, u32), fsl_eval::simulation::model::ModelKeyError> {
    use fsl_eval::simulation::model::ModelKeyError;
    let bad = || ModelKeyError::Unsupported("complete reset root key");
    if root_count == 0 {
        return Err(bad());
    }
    let parsed = scope.read(key.as_bytes())?;
    let Node::Array(parts) = parsed.root().node() else {
        return Err(bad());
    };
    if parts.len() != if root_count > 1 { 9 } else { 8 } {
        return Err(bad());
    }
    let root = if root_count > 1 {
        let part = parts.clone().nth(8).ok_or_else(bad)?;
        let bytes = scope.encode(&part)?;
        let text = std::str::from_utf8(&bytes).map_err(|_| bad())?;
        text.parse::<u32>().map_err(|_| bad())?
    } else {
        0
    };
    if usize::try_from(root).map_or(true, |root| root >= root_count) {
        return Err(bad());
    }
    let bytes = scope.encode(&ResetRoot {
        key: parsed.root(),
        root: None,
    })?;
    Ok((ProbabilityProductKey::from_canonical_bytes(bytes), root))
}

/// Borrowed model-key admission, shared by region, activation and control owners.
/// It owns no work or storage counter; refusals remain with the supplied caller.
pub(crate) struct ModelKeyScope<'a> {
    pub(crate) identity: filament_semantic_value::identity_limits::IdentityLimits,
    budget: RefCell<&'a mut dyn fsl_eval::simulation::model::ModelKeyBudget>,
    cancel: &'a Cancel,
}

impl<'a> ModelKeyScope<'a> {
    pub(crate) fn new(
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        budget: &'a mut dyn fsl_eval::simulation::model::ModelKeyBudget,
        cancel: &'a Cancel,
    ) -> Self {
        Self {
            identity,
            budget: RefCell::new(budget),
            cancel,
        }
    }

    pub(crate) fn poll(&self) -> Result<(), fsl_eval::simulation::model::ModelKeyError> {
        self.cancel.poll();
        match self.cancel.tripped() {
            Some(cause) => Err(fsl_eval::simulation::model::ModelKeyError::Cancelled(cause)),
            None => Ok(()),
        }
    }

    #[implements("FR-196-AC-28", "FSpec-FR-725-AC-14")]
    pub(crate) fn work(
        &self,
        units: usize,
    ) -> Result<(), fsl_eval::simulation::model::ModelKeyError> {
        use fsl_eval::simulation::model::ModelKeyError;
        self.poll()?;
        let result = self
            .budget
            .borrow_mut()
            .work(u64::try_from(units).map_err(|_| ModelKeyError::SizeOverflow)?);
        self.poll()?;
        result.map_err(|_| ModelKeyError::Denied)
    }

    /// Apply the same caller's original integer representation policy before
    /// inspecting or normalizing a constructed exact scalar.
    #[implements("FR-204-AC-45")]
    pub(crate) fn integer(
        &self,
        value: &filament_exact::Integer,
    ) -> Result<(), fsl_eval::simulation::model::ModelKeyError> {
        self.poll()?;
        let result = self.budget.borrow_mut().integer(value);
        self.poll()?;
        result.map_err(|_| fsl_eval::simulation::model::ModelKeyError::Denied)
    }

    #[implements("FR-196-AC-28", "FSpec-FR-725-AC-14")]
    pub(crate) fn reserve(
        &self,
        bytes: usize,
    ) -> Result<(), fsl_eval::simulation::model::ModelKeyError> {
        self.poll()?;
        let result = self.budget.borrow_mut().reserve(bytes);
        self.poll()?;
        result.map_err(|_| fsl_eval::simulation::model::ModelKeyError::Denied)
    }

    /// Native Exact allocations use the same original reservation. Callers
    /// poll after the operation so cancellation retains its original cause.
    #[implements("FR-204-AC-45")]
    pub(crate) fn exact_reservation(&self) -> impl filament_exact::Reservation + '_ + use<'_, 'a> {
        ModelKeyReserve(self)
    }

    pub(crate) fn vector<T>(
        &self,
        capacity: usize,
    ) -> Result<Vec<T>, fsl_eval::simulation::model::ModelKeyError> {
        use fsl_eval::simulation::model::ModelKeyError;
        let bytes = capacity
            .checked_mul(std::mem::size_of::<T>())
            .ok_or(ModelKeyError::SizeOverflow)?;
        self.reserve(bytes)?;
        let mut values = Vec::new();
        values.try_reserve_exact(capacity).map_err(|_| {
            ModelKeyError::Encoding(fsl_eval::simulation::EncodingRefusal::Allocation {
                requested: bytes,
            })
        })?;
        Ok(values)
    }

    pub(crate) fn compare(
        &self,
        left: &[u8],
        right: &[u8],
    ) -> Result<std::cmp::Ordering, fsl_eval::simulation::model::ModelKeyError> {
        self.work(left.len().min(right.len()).saturating_add(1))?;
        Ok(left.cmp(right))
    }

    pub(crate) fn encoding(
        &self,
        error: filament_canonical::Error,
    ) -> fsl_eval::simulation::model::ModelKeyError {
        use fsl_eval::simulation::model::ModelKeyError;
        match error {
            filament_canonical::Error::ReservationDenied { .. } => match self.poll() {
                Err(error) => error,
                Ok(()) => ModelKeyError::Denied,
            },
            other => ModelKeyError::Encoding(fsl_eval::simulation::EncodingRefusal::of(
                &other,
                self.identity,
            )),
        }
    }

    #[implements("FR-196-AC-28", "FSpec-FR-725-AC-14")]
    pub(crate) fn encode(
        &self,
        value: &impl Encode,
    ) -> Result<Vec<u8>, fsl_eval::simulation::model::ModelKeyError> {
        self.poll()?;
        let bytes =
            writer::encode_admitted(value, self.identity.input_bytes, &mut ModelKeyReserve(self))
                .map_err(|error| self.encoding(error))?;
        self.poll()?;
        Ok(bytes)
    }

    #[implements("FR-196-AC-28", "FSpec-FR-725-AC-14")]
    pub(crate) fn read(
        &self,
        bytes: &[u8],
    ) -> Result<filament_canonical::Document, fsl_eval::simulation::model::ModelKeyError> {
        use fsl_eval::simulation::model::ModelKeyError;
        self.work(bytes.len())?;
        let parsed = filament_canonical::read_with_reservation(
            bytes,
            self.identity.input_bytes,
            &mut ModelKeyReserve(self),
        )
        .map_err(|error| match error {
            filament_canonical::ReadError::ReservationDenied { .. } => match self.poll() {
                Err(error) => error,
                Ok(()) => ModelKeyError::Denied,
            },
            filament_canonical::ReadError::Allocation { requested } => {
                ModelKeyError::Encoding(fsl_eval::simulation::EncodingRefusal::Allocation {
                    requested,
                })
            }
            filament_canonical::ReadError::Limit(limit) => {
                ModelKeyError::Encoding(fsl_eval::simulation::EncodingRefusal::Limit(
                    fsl_foundation::diagnostic::LimitExceeded::new(
                        fsl_foundation::Setting::IdentityInputBytes,
                        self.identity.input_bytes,
                        u128::from(limit.required),
                    ),
                ))
            }
            _ => ModelKeyError::Unsupported("canonical product-key JSON"),
        })?;
        if !self.compare(&self.encode(&parsed)?, bytes)?.is_eq() {
            return Err(ModelKeyError::Unsupported("canonical product-key octets"));
        }
        Ok(parsed)
    }
}

struct ModelKeyReserve<'a, 'b>(&'a ModelKeyScope<'b>);
impl filament_exact::Reservation for ModelKeyReserve<'_, '_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_exact::ReservationDenied> {
        self.0
            .reserve(bytes)
            .map_err(|_| filament_exact::ReservationDenied)
    }
}
impl filament_canonical::Reservation for ModelKeyReserve<'_, '_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_canonical::ReservationDenied> {
        self.0
            .work(bytes)
            .and_then(|()| self.0.reserve(bytes))
            .map_err(|_| filament_canonical::ReservationDenied)
    }
}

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

pub(crate) fn same_model_state_key(
    left: &ProbabilityProductKey,
    right: &ProbabilityProductKey,
    limits: ProbabilityDocumentIoLimits,
    cancel: &Cancel,
    storage: &mut u64,
) -> Result<bool, ProbabilityDocumentError> {
    let admission = RefCell::new(writer::Admission::with_used(
        limits.storage_bytes,
        cancel,
        *storage,
    ));
    let result = (|| {
        let left = read(left.as_bytes(), limits.bytes, &admission)?;
        let right = read(right.as_bytes(), limits.bytes, &admission)?;
        let left = model_member(left.root())?;
        let right = model_member(right.root())?;
        let left = writer::encode_reserved(&left, limits.bytes, &admission)?;
        let right = writer::encode_reserved(&right, limits.bytes, &admission)?;
        Ok(left == right)
    })();
    *storage = admission.borrow().used();
    result
}

pub(crate) fn same_product_key(
    left: &ProbabilityProductKey,
    right: &ProbabilityProductKey,
    limits: ProbabilityDocumentIoLimits,
    cancel: &Cancel,
    storage: &mut u64,
) -> Result<bool, ProbabilityDocumentError> {
    let admission = RefCell::new(writer::Admission::with_used(
        limits.storage_bytes,
        cancel,
        *storage,
    ));
    let result = (|| {
        read(left.as_bytes(), limits.bytes, &admission)?;
        read(right.as_bytes(), limits.bytes, &admission)?;
        Ok(left.as_bytes() == right.as_bytes())
    })();
    *storage = admission.borrow().used();
    result
}

fn model_member(key: NodeRef<'_>) -> Result<NodeRef<'_>, ProbabilityDocumentError> {
    let Node::Array(parts) = key.node() else {
        return Err(ProbabilityDocumentError::Malformed);
    };
    let parts: Vec<_> = parts.collect();
    if parts.len() != 8
        || !matches!(
            parts[0].node(),
            Node::String("filament.probability-product-key/v1")
        )
    {
        return Err(ProbabilityDocumentError::Malformed);
    }
    let Node::Array(model) = parts[4].node() else {
        return Err(ProbabilityDocumentError::Malformed);
    };
    let model: Vec<_> = model.collect();
    if model.len() != 2
        || !matches!(
            model[0].node(),
            Node::String("filament.simulation.state-key/v1")
        )
    {
        return Err(ProbabilityDocumentError::Malformed);
    }
    Ok(model[1])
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

struct RootIndexedProduct<'a> {
    key: NodeRef<'a>,
    root: u64,
}

impl Encode for RootIndexedProduct<'_> {
    fn encode_into<S: Sink + ?Sized>(
        &self,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        let Node::Array(parts) = self.key.node() else {
            return Err(filament_canonical::Error::Serialize(
                "a key is an array".into(),
            ));
        };
        writer.begin_array()?;
        for part in parts {
            part.encode_into(writer)?;
        }
        writer.integer(i128::from(self.root))?;
        writer.end_array()
    }
}

pub(super) fn with_root_index(
    key: &ProbabilityProductKey,
    root: usize,
    limits: ProbabilityDocumentIoLimits,
    cancel: &Cancel,
    storage_used: &mut u64,
) -> Result<ProbabilityProductKey, ProbabilityDocumentError> {
    poll(cancel)?;
    let admission = RefCell::new(writer::Admission::with_used(
        limits.storage_bytes,
        cancel,
        *storage_used,
    ));
    let parsed = read(key.as_bytes(), limits.bytes, &admission)?;
    let root = u64::try_from(root).map_err(|_| ProbabilityDocumentError::Malformed)?;
    let bytes = writer::encode_reserved(
        &RootIndexedProduct {
            key: parsed.root(),
            root,
        },
        limits.bytes,
        &admission,
    )?;
    poll(cancel)?;
    *storage_used = admission.borrow().used();
    Ok(ProbabilityProductKey::from_canonical_bytes(bytes))
}
impl Encode for Product<'_> {
    fn encode_into<S: Sink + ?Sized>(
        &self,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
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
    use filament_canonical::{Reservation, ReservationDenied};
    use fsl_eval::simulation::model::ModelKeyError;
    use fsl_eval::simulation::EncodingRefusal;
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
    let model = filament_canonical::read_with_reservation(
        model_bytes,
        identity.input_bytes,
        &mut Reserve(budget),
    )
    .map_err(|error| match error {
        filament_canonical::ReadError::ReservationDenied { .. } => ModelKeyError::Denied,
        filament_canonical::ReadError::Allocation { requested } => {
            ModelKeyError::Encoding(EncodingRefusal::Allocation { requested })
        }
        filament_canonical::ReadError::Limit(limit) => ModelKeyError::Encoding(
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
            filament_canonical::Error::ReservationDenied { .. } => ModelKeyError::Denied,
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
            let parsed = filament_canonical::read_with_reservation(
                monitor.as_bytes(),
                identity.input_bytes,
                &mut Reserve(budget),
            )
            .map_err(|error| match error {
                filament_canonical::ReadError::ReservationDenied { .. } => ModelKeyError::Denied,
                filament_canonical::ReadError::Allocation { requested } => {
                    ModelKeyError::Encoding(EncodingRefusal::Allocation { requested })
                }
                filament_canonical::ReadError::Limit(limit) => ModelKeyError::Encoding(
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
                        filament_canonical::Error::ReservationDenied { .. } => {
                            ModelKeyError::Denied
                        }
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
            filament_canonical::Error::ReservationDenied { .. } => ModelKeyError::Denied,
            other => ModelKeyError::Encoding(EncodingRefusal::of(&other, identity)),
        })?;
    poll()?;
    Ok(ProbabilityProductKey::from_canonical_bytes(bytes))
}

fn read<'a>(
    bytes: &[u8],
    max_bytes: u64,
    admission: &RefCell<writer::Admission<'a>>,
) -> Result<filament_canonical::Document, ProbabilityDocumentError> {
    let result = filament_canonical::read_with_reservation(
        bytes,
        max_bytes,
        &mut writer::Reserve(admission),
    );
    if let Some(error) = admission.borrow_mut().take_stop() {
        return Err(error);
    }
    let document = result.map_err(|error| match error {
        filament_canonical::ReadError::Limit(limit) => {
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
/// [`filament_canonical::ReadError::Allocation`] or
/// [`filament_canonical::Error::Allocation`], as the latter, when memory runs
/// out before the bytes are judged.
pub(crate) fn is_model_state_key(bytes: &[u8]) -> Result<bool, filament_canonical::Error> {
    let length = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
    let document = match filament_canonical::read(bytes, length) {
        Ok(document) => document,
        Err(filament_canonical::ReadError::Allocation { requested }) => {
            return Err(filament_canonical::Error::Allocation { requested });
        }
        Err(_) => return Ok(false),
    };
    if !model_form(document.root()) {
        return Ok(false);
    }
    // The canonical text of an input can be longer than the input itself, so
    // the comparison, not a byte limit, decides.
    let canonical =
        filament_canonical::to_vec(&document, filament_canonical::Limits::new(u64::MAX))?;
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
        || !node_key_form(unit[1])
        || canonical_count(parts[3]).is_none_or(|scale| scale == 0)
    {
        return false;
    }
    let Node::Array(clocks) = parts[4].node() else {
        return false;
    };
    let clocks = clocks.collect::<Vec<_>>();
    let mut previous_clock = None;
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
        let Node::Array(identity) = clock[0].node() else {
            return false;
        };
        let identity = identity.collect::<Vec<_>>();
        if !node_key_has_model_object_domain(identity[0]) {
            return false;
        }
        let encoded_identity = match filament_canonical::to_vec(
            &clock[0],
            filament_canonical::Limits::new(u64::MAX),
        ) {
            Ok(encoded) => encoded,
            Err(_) => return false,
        };
        if previous_clock
            .as_ref()
            .is_some_and(|previous: &Vec<u8>| previous >= &encoded_identity)
        {
            return false;
        }
        previous_clock = Some(encoded_identity);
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

fn node_key_form(node: NodeRef<'_>) -> bool {
    let Node::Object(members) = node.node() else {
        return false;
    };
    members.len() == 3
        && node.get("package").is_some_and(
            |value| matches!(value.node(), Node::String(package) if !package.is_empty()),
        )
        && node
            .get("path")
            .is_some_and(|value| matches!(value.node(), Node::Array(path) if path.len() > 0))
        && node.get("ordinal").is_some()
}

fn node_key_has_model_object_domain(node: NodeRef<'_>) -> bool {
    if !node_key_form(node) {
        return false;
    }
    let Some(path) = node.get("path") else {
        return false;
    };
    let Node::Array(path) = path.node() else {
        return false;
    };
    let path = path.collect::<Vec<_>>();
    path.len() == 3
        && matches!(path[0].node(), Node::String("model"))
        && matches!(path[1].node(), Node::String("object_type"))
        && matches!(path[2].node(), Node::String(name) if !name.is_empty())
}
/// The same complete General key boundary on borrowed canonical nodes. All
/// recursively referenced keys use this caller's original admission.
#[implements("FR-920-AC-11", "FR-196-AC-28", "FSpec-FR-725-AC-14")]
pub(in crate::probability_certificate) fn admit_general_node_with_scope(
    node: NodeRef<'_>,
    scope: &ModelKeyScope<'_>,
) -> Result<super::GeneralLongRunControl, fsl_eval::simulation::model::ModelKeyError> {
    use super::GeneralLongRunControl;
    use fsl_eval::simulation::model::ModelKeyError;
    let bad = || ModelKeyError::Unsupported("complete General product key");
    let Node::Array(parts) = node.node() else {
        return Err(bad());
    };
    if parts.len() != 8 {
        return Err(bad());
    }
    let part = |index| parts.clone().nth(index).ok_or_else(bad);
    scope.work(8)?;
    if !matches!(
        part(0)?.node(),
        Node::String("filament.probability-product-key/v1")
    ) {
        return Err(bad());
    }
    let instance = !matches!(part(2)?.node(), Node::Null);
    let active = matches!(part(3)?.node(), Node::String("waiting" | "active"));
    if instance != active
        || !instance && !matches!(part(3)?.node(), Node::Null)
        || !matches!(part(6)?.node(), Node::Null)
    {
        return Err(bad());
    }
    let Node::Array(mut envelope) = part(4)?.node() else {
        return Err(bad());
    };
    if envelope.len() != 2
        || !matches!(
            envelope.next().map(|node| node.node()),
            Some(Node::String("filament.simulation.state-key/v1"))
        )
    {
        return Err(bad());
    }
    let model = envelope.next().ok_or_else(bad)?;
    let Node::Array(model_parts) = model.node() else {
        return Err(bad());
    };
    let discrete = model_parts.clone().nth(1).ok_or_else(bad)?;
    if !matches!(discrete.node(), Node::Object(_)) || !model_form(discrete) {
        return Err(bad());
    }
    let Node::Array(mut unit) = model_parts.clone().nth(2).ok_or_else(bad)?.node() else {
        return Err(bad());
    };
    if unit.len() != 2
        || !matches!(
            unit.next().map(|node| node.node()),
            Some(Node::String("declared"))
        )
    {
        return Err(bad());
    }
    super::super::region_key::admit_model_with_scope(model, true, false, 1, scope)?;
    let control = GeneralLongRunControl::from_node_with_scope(part(5)?, scope)?;
    if matches!(part(3)?.node(), Node::String("waiting")) && control.held() {
        return Err(bad());
    }
    match (&control, part(7)?.node()) {
        (GeneralLongRunControl::Operation { identity, .. }, Node::Array(mut pending)) => {
            if pending.len() != 3
                || !matches!(
                    pending.next().map(|node| node.node()),
                    Some(Node::String("drawn"))
                )
            {
                return Err(bad());
            }
            let schedule = scope.encode(&pending.next().ok_or_else(bad)?)?;
            if !scope.compare(&schedule, identity.as_bytes())?.is_eq()
                || !matches!(pending.next().map(|node| node.node()), Some(Node::Array(_)))
            {
                return Err(bad());
            }
        }
        (GeneralLongRunControl::Operation { .. }, _) => return Err(bad()),
        (_, Node::Null) => {}
        (GeneralLongRunControl::Tied { remaining, .. }, Node::Array(mut pending)) => {
            if pending.len() != 2
                || !matches!(
                    pending.next().map(|node| node.node()),
                    Some(Node::String("tied"))
                )
            {
                return Err(bad());
            }
            let Node::Array(schedules) = pending.next().ok_or_else(bad)?.node() else {
                return Err(bad());
            };
            if schedules.len() != remaining.len() {
                return Err(bad());
            }
            for (schedule, expected) in schedules.zip(remaining) {
                if !scope
                    .compare(&scope.encode(&schedule)?, expected.as_bytes())?
                    .is_eq()
                {
                    return Err(bad());
                }
            }
        }
        _ => return Err(bad()),
    }
    Ok(control)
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
    ) -> Result<(), filament_canonical::Error> {
        let Node::Array(parts) = self.key.node() else {
            return Err(filament_canonical::Error::Serialize(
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
    if parts.len() != 8 && parts.len() != 9 {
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

/// The existing activation event owner with the original caller's admission.
#[implements("FR-196-AC-14", "FR-196-AC-28", "FSpec-FR-725-AC-14")]
pub(crate) fn activated_product_key_with_budget(
    key: &ProbabilityProductKey,
    instance: &ObjectReference,
    phase: ActivationPhase,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    budget: &mut dyn fsl_eval::simulation::model::ModelKeyBudget,
    cancel: &Cancel,
) -> Result<ProbabilityProductKey, fsl_eval::simulation::model::ModelKeyError> {
    let scope = ModelKeyScope::new(identity, budget, cancel);
    let parsed = scope.read(key.as_bytes())?;
    let Node::Array(parts) = parsed.root().node() else {
        return Err(fsl_eval::simulation::model::ModelKeyError::Unsupported(
            "complete activation key",
        ));
    };
    if parts.len() != 8 {
        return Err(fsl_eval::simulation::model::ModelKeyError::Unsupported(
            "complete activation key",
        ));
    }
    let activated = Activated {
        key: parsed.root(),
        instance,
        phase: phase.tag(),
    };
    scope
        .encode(&activated)
        .map(ProbabilityProductKey::from_canonical_bytes)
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
#[implements("FR-196-AC-9", "FR-196-AC-18")]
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
    let step_measure = step_measure_key(parts[5], window);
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
            // FR-204 D1's `within n steps` measure carries a discrete
            // remaining-position count and no elapsed claim-clock slot.
            let fraction = window
                && matches!(tag, Some(Node::String("fraction")))
                && matches!(second.map(|part| part.node()), Some(Node::Null))
                && matches!(
                    third.map(|part| part.node()),
                    Some(Node::String("collecting" | "complete"))
                );
            if !(deadline || measure || step_measure || fraction) {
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
        // FR-204 D1 uses the ordinary Steps/Reward accumulator without an
        // elapsed claim-clock axis.
        (false, Node::Array(accumulator))
            if step_measure && step_measure_accumulator(accumulator.clone()) => {}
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
    admit_root(parts)
}

#[implements("FR-196-AC-9", "FR-196-AC-18")]
pub(super) fn admit_root(parts: &[NodeRef<'_>]) -> Result<(), ProbabilityDocumentError> {
    if let Some(root) = parts.get(8) {
        let Node::Number(number) = root.node() else {
            return Err(ProbabilityDocumentError::Malformed);
        };
        if number
            .text()
            .parse::<u64>()
            .ok()
            .is_none_or(|value| value.to_string() != number.text())
        {
            return Err(ProbabilityDocumentError::Malformed);
        }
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

/// FR-204 D1's count-bearing measure monitor, with no elapsed/window axis.
fn step_measure_key(monitor: NodeRef<'_>, window: bool) -> bool {
    if window {
        return false;
    }
    let Node::Array(parts) = monitor.node() else {
        return false;
    };
    parts.len() == 3
        && matches!(
            parts.clone().next().map(|part| part.node()),
            Some(Node::String("measure"))
        )
        && matches!(
            parts.clone().nth(1).map(|part| part.node()),
            Some(Node::Number(_))
        )
        && matches!(
            parts.clone().nth(2).map(|part| part.node()),
            Some(Node::String(
                "inactive" | "active" | "complete" | "censored"
            ))
        )
}

/// FR-920's accumulator of a time-window measure, in FR-196's encoding:
/// `["steps",activated,amount]`, `["reward",activated,reward,unit,amount]`
/// or `["weighted-fraction",reward,unit,true_sum,total_sum]`. The values
/// themselves are the rebuild's to compare.
#[implements("FR-920-AC-15")]
fn window_accumulator(accumulator: filament_canonical::Items<'_>) -> bool {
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
    let delay_unit = |part: NodeRef<'_>| {
        let Node::Array(unit) = part.node() else {
            return false;
        };
        unit.len() == 2
            && matches!(
                unit.clone().next().map(|tag| tag.node()),
                Some(Node::String("declared"))
            )
            && unit.clone().nth(1).is_some_and(node_key_form)
    };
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
            let delay = parts
                .get(1)
                .is_some_and(|weight| matches!(weight.node(), Node::String(WINDOW_DELAY_WEIGHT)));
            parts.len() == 5
                && (reward(parts[1]) || delay)
                && (if delay {
                    delay_unit(parts[2])
                } else {
                    unit(parts[2])
                })
                && rational(parts[3])
                && rational(parts[4])
        }
        _ => false,
    }
}

/// FR-204 D1 accepts only the discrete step or reward accumulator forms.
fn step_measure_accumulator(accumulator: filament_canonical::Items<'_>) -> bool {
    let parts = accumulator.collect::<Vec<_>>();
    match parts.first().map(|tag| tag.node()) {
        Some(Node::String("steps")) => {
            parts.len() == 3
                && matches!(parts[1].node(), Node::Bool(_))
                && matches!(parts[2].node(), Node::String(_))
        }
        Some(Node::String("reward")) => {
            parts.len() == 5
                && matches!(parts[1].node(), Node::Bool(_))
                && matches!(parts[2].node(), Node::Array(reward) if reward.len() == 2)
                && matches!(parts[3].node(), Node::Null | Node::Array(_))
                && matches!(parts[4].node(), Node::Array(pair) if pair.len() == 2)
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

fn pending_form(mut pending: filament_canonical::Items<'_>) -> PendingForm {
    let length = pending.len();
    let tag = pending.next().map(|part| part.node());
    let second = pending.next().map(|part| part.node());
    let schedules = |items: filament_canonical::Items<'_>| {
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

    #[trace("FR-196-AC-18")]
    #[test]
    fn root_index_key_admission_shares_its_storage_ceiling() {
        let model = super::super::tests::model_bytes(0);
        let cancel = Cancel::new();
        let limits = ProbabilityDocumentIoLimits::default();
        let key = model_product_key(None, model, None, limits, &cancel).unwrap();
        let mut first_storage = 0;
        with_root_index(&key, 0, limits, &cancel, &mut first_storage).unwrap();
        assert!(first_storage > 0);

        let limits = ProbabilityDocumentIoLimits {
            storage_bytes: first_storage,
            ..limits
        };
        let mut used = 0;
        with_root_index(&key, 0, limits, &cancel, &mut used).unwrap();
        assert_eq!(used, first_storage);
        assert!(matches!(
            with_root_index(&key, 1, limits, &cancel, &mut used),
            Err(ProbabilityDocumentError::Limit {
                limit: ProbabilityDocumentLimit::StorageBytes,
                bound,
                actual,
            }) if bound == first_storage && actual > bound
        ));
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
        assert!(matches!(
            ProbabilityProductKey::for_model_state_with_limits(None, model, exact, &cancel),
            Err(ProbabilityDocumentError::Cancelled(CancelCause::Deadline))
        ));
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
                unit: json!([
                    "declared",
                    fsl_foundation::node_wire::node_key_to_json(&crate::fixture_node(0)).unwrap()
                ]),
                scale: 1,
                clocks: Vec::new(),
                deadline: (!window).then_some(crate::DigitalDeadlineKey {
                    limit: 5,
                    elapsed: 2,
                }),
                tail: crate::DigitalTail::Running,
                monitor: Some(monitor.into()),
                accumulator: Some(accumulator),
                pending: None,
                elapsed: None,
                window: window.then_some((5, 2)),
            })
            .unwrap();
            let parsed: Value = serde_json::from_slice(encoded.as_bytes()).unwrap();
            let bytes = serde_json::to_vec(&parsed).unwrap();
            let document = filament_canonical::read_bounded(&bytes, 1 << 20, 1 << 20).unwrap();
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
        assert_eq!((key(true, measure("active"), steps.clone())).unwrap(), ());
        assert_eq!(
            (key(
                true,
                measure("unactivated"),
                json!(["steps", false, ["above-bound"]])
            ))
            .unwrap(),
            ()
        );
        assert_eq!(
            (key(true, measure("censored"), accumulate.clone())).unwrap(),
            ()
        );
        assert_eq!(
            (key(true, collecting.clone(), fraction.clone())).unwrap(),
            ()
        );
        assert!(matches!(
            key(false, measure("active"), steps),
            Err(ProbabilityDocumentError::Unsupported)
        ));
        assert!(matches!(
            key(false, collecting, fraction.clone()),
            Err(ProbabilityDocumentError::Malformed)
        ));
        assert!(matches!(
            key(true, measure("active"), json!(["steps", true])),
            Err(ProbabilityDocumentError::Malformed)
        ));
        assert!(matches!(
            key(true, measure("pending"), fraction),
            Err(ProbabilityDocumentError::Malformed)
        ));
    }

    #[trace("FR-920-AC-15", "FSpec-FR-725-AC-25")]
    #[test]
    fn delay_window_native_shape_rejects_wrong_literal_unit_and_arity() {
        let unit = json!([
            "declared",
            fsl_foundation::node_wire::node_key_to_json(&crate::fixture_node(0)).unwrap()
        ]);
        let discrete: Value = serde_json::from_slice(super::super::tests::model_bytes(0)).unwrap();
        let admit = |accumulator: Value| {
            let key = crate::digital_probability_product_key(crate::DigitalProductKeyInput {
                binding: None,
                discrete: discrete.clone(),
                unit: unit.clone(),
                scale: 1,
                clocks: Vec::new(),
                deadline: None,
                tail: crate::DigitalTail::Running,
                monitor: Some(json!(["fraction", null, "collecting"]).into()),
                accumulator: Some(accumulator),
                pending: None,
                elapsed: None,
                window: Some((5, 2)),
            })
            .unwrap();
            let document =
                filament_canonical::read_bounded(key.as_bytes(), 1 << 20, 1 << 20).unwrap();
            let Node::Array(parts) = document.root().node() else {
                panic!("a product array");
            };
            admit_parts(&parts.collect::<Vec<_>>(), false)
        };
        let honest = json!(["weighted-fraction", "delay", unit, ["3", "1"], ["5", "1"]]);
        assert_eq!((admit(honest.clone())).unwrap(), ());
        for (member, value) in [
            (1, json!("elapsed")),
            (1, json!(7)),
            (2, Value::Null),
            (2, json!([])),
            (2, json!(["derived", unit[1]])),
            (2, json!(["declared", 7])),
        ] {
            let mut changed = honest.clone();
            changed[member] = value;
            assert!(matches!(
                admit(changed),
                Err(ProbabilityDocumentError::Malformed)
            ));
        }
        let mut changed = honest.clone();
        changed.as_array_mut().unwrap().pop();
        assert!(matches!(
            admit(changed),
            Err(ProbabilityDocumentError::Malformed)
        ));
        let mut changed = honest;
        changed.as_array_mut().unwrap().push(Value::Null);
        assert!(matches!(
            admit(changed),
            Err(ProbabilityDocumentError::Malformed)
        ));
    }
    fn pending_funded<T>(
        bound: u64,
        cancel: &Cancel,
        operation: impl FnOnce(
            &mut dyn fsl_eval::simulation::model::ModelKeyBudget,
        ) -> Result<T, fsl_eval::simulation::model::ModelKeyError>,
    ) -> (Result<T, ProbabilityDocumentError>, u64) {
        let mut meter = filament_exact::Meter::new(crate::AccountingLimits::default().0)
            .with_cancel(cancel.clone());
        let mut used = 0;
        let result = {
            let mut admission =
                crate::ProbabilityKeyAdmission::new(&mut meter, &mut used, bound, cancel);
            operation(&mut admission).map_err(|error| admission.refusal(error))
        };
        (result, used)
    }

    #[trace("FR-196-AC-25", "FR-196-AC-28")]
    #[test]
    fn native_pending_substitution_preserves_root_and_all_other_slots_and_distinguishes_full_draws()
    {
        let cancel = Cancel::new();
        let identity = filament_semantic_value::identity_limits::IdentityLimits::default();
        let key = ProbabilityProductKey::for_model_state(None, super::super::tests::model_bytes(0))
            .unwrap();
        let (rooted, _) = pending_funded(u64::MAX, &cancel, |budget| {
            key.with_reset_root_with_budget(1, 2, identity, budget, &cancel)
        });
        let rooted = rooted.unwrap();
        let before: Value = serde_json::from_slice(rooted.as_bytes()).unwrap();
        let mut outputs = Vec::new();
        for pending in [
            br#"["drawn",[{"node":"A","package":"fixture"},{"receiver":"original"},[{"field":{"node":"x","package":"fixture"},"object":{"receiver":"original"},"path":[],"type":"clock_place"}]],[]]"#.as_slice(),
            br#"["drawn",[{"node":"A","package":"fixture"},{"receiver":"original"},[{"field":{"node":"y","package":"fixture"},"object":{"receiver":"original"},"path":[],"type":"clock_place"}]],[]]"#.as_slice(),
            br#"["drawn",[{"node":"A","package":"fixture"},{"receiver":"original"},[{"field":{"node":"x","package":"fixture"},"object":{"receiver":"original"},"path":[],"type":"clock_place"}]],[true]]"#.as_slice(),
        ] {
            let (attached, _) = pending_funded(u64::MAX, &cancel, |budget| {
                rooted.with_pending_with_budget(pending, identity, budget, &cancel)
            });
            let attached = attached.unwrap();
            let after: Value = serde_json::from_slice(attached.as_bytes()).unwrap();
            for index in [0, 1, 2, 3, 4, 5, 6, 8] {
                assert_eq!(after[index], before[index], "only pending changes");
            }
            assert_eq!(after[7], serde_json::from_slice::<Value>(pending).unwrap());
            assert_eq!(after[8], 1);
            outputs.push(attached);
        }
        assert!(outputs[0] != outputs[1] && outputs[0] != outputs[2]);
        assert_eq!(
            key.as_bytes(),
            ProbabilityProductKey::for_model_state(None, super::super::tests::model_bytes(0))
                .unwrap()
                .as_bytes(),
            "no-Pending construction remains byte identical"
        );
        for pending in [
            br#"["tied",[]]"#.as_slice(),
            br#"["drawn",[],[]]"#.as_slice(),
        ] {
            assert!(pending_funded(u64::MAX, &cancel, |budget| {
                key.with_pending_with_budget(pending, identity, budget, &cancel)
            })
            .0
            .is_err());
        }
    }

    #[trace("FR-196-AC-25", "FR-196-AC-28", "FSpec-FR-725-AC-14")]
    #[test]
    fn native_pending_substitution_retains_spent_prefix_and_original_cancellation() {
        let cancel = Cancel::new();
        let identity = filament_semantic_value::identity_limits::IdentityLimits::default();
        let key = ProbabilityProductKey::for_model_state(None, super::super::tests::model_bytes(0))
            .unwrap();
        let pending =
            br#"["drawn",[{"node":"A","package":"fixture"},{"receiver":"original"},[]],[]]"#;
        let (first, required) = pending_funded(u64::MAX, &cancel, |budget| {
            key.with_pending_with_budget(pending, identity, budget, &cancel)
        });
        assert!(first.is_ok() && required > 0);
        let mut meter = filament_exact::Meter::new(crate::AccountingLimits::default().0);
        let mut used = 0;
        {
            let mut admission =
                crate::ProbabilityKeyAdmission::new(&mut meter, &mut used, required, &cancel);
            key.with_pending_with_budget(pending, identity, &mut admission, &cancel)
                .unwrap();
            assert!(matches!(
                key.with_pending_with_budget(pending, identity, &mut admission, &cancel),
                Err(fsl_eval::simulation::model::ModelKeyError::Denied)
            ));
        }
        assert_eq!(
            used, required,
            "the failed second call cannot reset or refund the first call"
        );
        let cancelled = Cancel::new();
        cancelled.cancel(filament_exact::CancelCause::Deadline);
        let (result, spent) = pending_funded(u64::MAX, &cancelled, |budget| {
            key.with_pending_with_budget(pending, identity, budget, &cancelled)
        });
        assert!(matches!(
            result,
            Err(ProbabilityDocumentError::Cancelled(
                filament_exact::CancelCause::Deadline
            ))
        ));
        assert_eq!(spent, 0);
    }
}
