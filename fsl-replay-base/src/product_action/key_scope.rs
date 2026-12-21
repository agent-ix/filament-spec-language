// SPDX-License-Identifier: AGPL-3.0-or-later
//! Caller-owned admission of canonical model keys, shared by the product
//! actions and the checkers that read and write those keys.

use filament_canonical::{Encode, Error, Reservation, ReservationDenied, Sink};
use filament_exact::{Bounds, StorageBudget, StorageLease};
use fsl_eval::simulation::model::ModelKeyError;
use ix_trace_rs::implements;
use std::cell::RefCell;

/// Borrowed model-key admission, shared by region, activation and control
/// owners. Work polls the caller's route bounds; every byte the scope's
/// documents and buffers retain is reserved from the caller's storage owner
/// first and released when the scope ends.
#[doc(hidden)]
pub struct ModelKeyScope<'a> {
    #[doc(hidden)]
    pub identity: filament_semantic_value::identity_limits::IdentityLimits,
    bounds: &'a Bounds,
    storage: &'a StorageBudget,
    held: RefCell<Option<StorageLease>>,
    failure: RefCell<Option<ModelKeyError>>,
}

impl<'a> ModelKeyScope<'a> {
    #[doc(hidden)]
    pub fn new(
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        bounds: &'a Bounds,
        storage: &'a StorageBudget,
    ) -> Self {
        Self {
            identity,
            bounds,
            storage,
            held: RefCell::new(None),
            failure: RefCell::new(None),
        }
    }

    /// The caller's route bounds.
    #[doc(hidden)]
    pub fn bounds(&self) -> &'a Bounds {
        self.bounds
    }

    /// The caller's storage owner.
    #[doc(hidden)]
    pub fn storage(&self) -> &'a StorageBudget {
        self.storage
    }

    #[doc(hidden)]
    pub fn poll(&self) -> Result<(), ModelKeyError> {
        self.bounds.poll().map_err(ModelKeyError::Stopped)
    }

    #[implements("FR-196-AC-28", "FSpec-FR-725-AC-14")]
    #[doc(hidden)]
    pub fn work(&self, units: usize) -> Result<(), ModelKeyError> {
        u64::try_from(units).map_err(|_| ModelKeyError::SizeOverflow)?;
        self.poll()
    }

    /// Apply the caller's integer bound before inspecting or normalizing a
    /// constructed exact scalar.
    #[implements("FR-204-AC-45")]
    #[doc(hidden)]
    pub fn integer(&self, value: &filament_exact::Integer) -> Result<(), ModelKeyError> {
        self.poll()?;
        self.bounds
            .check(
                filament_exact::LimitKind::IntegerBits,
                value.magnitude_bits(),
            )
            .map_err(ModelKeyError::Stopped)
    }

    #[implements("FR-196-AC-28", "FSpec-FR-725-AC-14")]
    #[doc(hidden)]
    pub fn reserve(&self, bytes: usize) -> Result<(), ModelKeyError> {
        self.poll()?;
        let bytes = u64::try_from(bytes).map_err(|_| ModelKeyError::SizeOverflow)?;
        let mut held = self.held.borrow_mut();
        match held.as_mut() {
            Some(lease) => {
                let total = lease
                    .bytes()
                    .checked_add(bytes)
                    .ok_or(ModelKeyError::SizeOverflow)?;
                lease.resize(total)?;
            }
            None => *held = Some(self.storage.reserve(bytes)?),
        }
        Ok(())
    }

    #[doc(hidden)]
    pub fn vector<T>(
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
            ModelKeyError::Encoding(fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                requested: bytes,
            })
        })?;
        Ok(values)
    }

    #[doc(hidden)]
    pub fn compare(
        &self,
        left: &[u8],
        right: &[u8],
    ) -> Result<std::cmp::Ordering, fsl_eval::simulation::model::ModelKeyError> {
        self.work(left.len().min(right.len()).saturating_add(1))?;
        let shared = left.len().min(right.len());
        let mut at = 0;
        while at < shared {
            self.poll()?;
            let end = at.saturating_add(256).min(shared);
            let order = left[at..end].cmp(&right[at..end]);
            if !order.is_eq() {
                return Ok(order);
            }
            at = end;
        }
        Ok(left.len().cmp(&right.len()))
    }

    /// The refusal behind a reservation the canonical codec saw denied.
    fn denial(&self) -> ModelKeyError {
        match self.failure.borrow_mut().take() {
            Some(error) => error,
            None => match self.poll() {
                Err(error) => error,
                Ok(()) => ModelKeyError::Unsupported("canonical product-key reservation"),
            },
        }
    }

    pub(crate) fn encoding(
        &self,
        error: filament_canonical::Error,
    ) -> fsl_eval::simulation::model::ModelKeyError {
        use fsl_eval::simulation::model::ModelKeyError;
        match error {
            filament_canonical::Error::ReservationDenied { .. } => self.denial(),
            other => ModelKeyError::Encoding(fsl_foundation::diagnostic::EncodingRefusal::of(
                &other,
                self.identity,
            )),
        }
    }

    #[implements("FR-196-AC-28", "FSpec-FR-725-AC-14")]
    #[doc(hidden)]
    pub fn encode(
        &self,
        value: &impl Encode,
    ) -> Result<Vec<u8>, fsl_eval::simulation::model::ModelKeyError> {
        self.poll()?;
        let bytes = encode_admitted(value, self.identity.input_bytes, &mut ModelKeyReserve(self))
            .map_err(|error| self.encoding(error))?;
        self.poll()?;
        Ok(bytes)
    }

    #[implements("FR-196-AC-28", "FSpec-FR-725-AC-14")]
    #[doc(hidden)]
    pub fn read(
        &self,
        bytes: &[u8],
    ) -> Result<filament_canonical::Document, fsl_eval::simulation::model::ModelKeyError> {
        use fsl_eval::simulation::model::ModelKeyError;
        self.work(bytes.len())?;
        let parsed =
            filament_canonical::read_with_reservation(
                bytes,
                self.identity.input_bytes,
                &mut ModelKeyReserve(self),
            )
            .map_err(|error| match error {
                filament_canonical::ReadError::ReservationDenied { .. } => self.denial(),
                filament_canonical::ReadError::Allocation { requested } => ModelKeyError::Encoding(
                    fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested },
                ),
                filament_canonical::ReadError::Limit(limit) => {
                    ModelKeyError::Encoding(fsl_foundation::diagnostic::EncodingRefusal::Limit(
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
impl filament_canonical::Reservation for ModelKeyReserve<'_, '_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_canonical::ReservationDenied> {
        self.0
            .work(bytes)
            .and_then(|()| self.0.reserve(bytes))
            .map_err(|error| {
                let mut failure = self.0.failure.borrow_mut();
                if failure.is_none() {
                    *failure = Some(error);
                }
                filament_canonical::ReservationDenied
            })
    }
}

/// Reserve canonical staging and destination capacity against the same caller.
#[implements("FR-201-AC-9", "FR-255-AC-1")]
#[doc(hidden)]
pub fn encode_admitted(
    value: &impl Encode,
    bytes: u64,
    reservation: &mut dyn Reservation,
) -> Result<Vec<u8>, Error> {
    let shared = RefCell::new(reservation);
    struct Shared<'a, 'b>(&'a RefCell<&'b mut dyn Reservation>);
    impl Reservation for Shared<'_, '_> {
        fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
            self.0.borrow_mut().reserve(bytes)
        }
    }
    struct Output<'a, 'b, 'c> {
        bytes: &'a mut Vec<u8>,
        reservation: &'b RefCell<&'c mut dyn Reservation>,
    }
    impl Sink for Output<'_, '_, '_> {
        fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), Error> {
            self.reservation
                .borrow_mut()
                .reserve(bytes.len())
                .map_err(|_| Error::ReservationDenied {
                    requested: bytes.len(),
                })?;
            self.bytes
                .try_reserve_exact(bytes.len())
                .map_err(|_| Error::Allocation {
                    requested: bytes.len(),
                })?;
            self.bytes.extend_from_slice(bytes);
            Ok(())
        }
    }
    let mut output = Vec::new();
    let mut sink = Output {
        bytes: &mut output,
        reservation: &shared,
    };
    filament_canonical::encode_in_order_with_reservation(
        &mut sink,
        value,
        filament_canonical::Limits::new(bytes),
        &mut Shared(&shared),
    )?;
    Ok(output)
}
