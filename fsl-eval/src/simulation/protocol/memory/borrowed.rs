// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrowed memory keys through the existing admitted canonical writer.

use ix_trace_rs::implements;
use std::cell::RefCell;

use filament_canonical::{
    Error, InitializedKind, Limits, Reservation, ReservationDenied, ReservationRequest, Sink,
    WorkKind, Writer,
};

use super::super::identity::IdentityValue;
use super::super::ra::RaComponent;
use crate::simulation::footprint::Location;
use crate::simulation::model::encode::{sort_admitted, EncodeAdmission};

#[implements("FR-120-AC-42")]
pub(in super::super) fn unavailable(
    admission: &mut EncodeAdmission<'_>,
    reason: &'static str,
) -> Error {
    match admission {
        EncodeAdmission::Funded(reject) => reject(reason),
        EncodeAdmission::Legacy => Error::Serialize(format!(
            "{reason} has no typed canonical form in a model state"
        )),
    }
}

/// Native counts are decimal strings in the existing key format.
#[implements("FR-1051-AC-43")]
pub(in super::super) fn write_count<S: Sink + ?Sized>(
    mut value: u128,
    writer: &mut Writer<'_, S>,
) -> Result<(), Error> {
    let mut digits = [0u8; 40];
    let mut start = digits.len();
    loop {
        writer.admit_work(WorkKind::DocumentVisit, 1)?;
        start -= 1;
        digits[start] = b'0' + (value % 10) as u8;
        value /= 10;
        if value == 0 {
            break;
        }
    }
    let text = std::str::from_utf8(&digits[start..])
        .map_err(|_| Error::Serialize("decimal digits are UTF-8".into()))?;
    writer.string(text)
}

/// The refusal of a caller-supplied writer admission, whose own cause the
/// admission holds.
pub(in super::super) const ADMISSION_REFUSED: &str = "canonical writer admission refused";

/// The same native writer failure projection used by the Sc owner.
#[implements("FR-120-AC-42", "FR-1051-AC-43")]
pub(in super::super) fn finish_native(
    result: Result<(), Error>,
    unsupported: Option<&'static str>,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
) -> Result<(), crate::simulation::model::ModelKeyError> {
    use crate::simulation::model::ModelKeyError;
    if let Some(reason) = unsupported {
        return Err(ModelKeyError::Unsupported(reason));
    }
    result.map_err(|error| match error {
        Error::ReservationDenied { .. } | Error::AdmissionDenied { .. } => {
            ModelKeyError::Unsupported(ADMISSION_REFUSED)
        }
        Error::Allocation { .. } | Error::Limit(_) => ModelKeyError::Encoding(
            fsl_foundation::diagnostic::EncodingRefusal::of(&error, identity),
        ),
        _ => ModelKeyError::Unsupported("memory component writer"),
    })
}

/// A key borrows the original owner; it retains neither a tree nor bytes.
#[derive(Clone, Copy)]
pub(in super::super) enum MemoryKey<'a> {
    Value(IdentityValue<'a>),
    Tagged(&'static str, &'static str, IdentityValue<'a>),
    Tag(&'static str),
    Location(&'a RaComponent, &'a Location),
    TaggedLocation(&'static str, &'a RaComponent, &'a Location),
    Event(&'a RaComponent, u64),
    Edge(&'a RaComponent, u64, u64),
}

impl MemoryKey<'_> {
    #[implements("FR-120-AC-42")]
    pub(in super::super) fn write<S: Sink + ?Sized>(
        self,
        writer: &mut Writer<'_, S>,
        admission: &mut EncodeAdmission<'_>,
    ) -> Result<(), Error> {
        match self {
            Self::Value(value) => value.write_admitted(writer, admission),
            Self::Tagged(tag, field, value) => {
                writer.begin_object()?;
                writer.name("type")?;
                writer.string(tag)?;
                writer.name(field)?;
                value.write_admitted(writer, admission)?;
                writer.end_object()
            }
            Self::Tag(tag) => {
                writer.begin_object()?;
                writer.name("type")?;
                writer.string(tag)?;
                writer.end_object()
            }
            Self::Location(owner, location) => {
                owner.write_borrowed_location(location, writer, admission)
            }
            Self::TaggedLocation(tag, owner, location) => {
                writer.begin_object()?;
                writer.name("type")?;
                writer.string(tag)?;
                writer.name("location")?;
                owner.write_borrowed_location(location, writer, admission)?;
                writer.end_object()
            }
            Self::Event(owner, id) => owner.write_borrowed_event(id, writer, admission),
            Self::Edge(owner, left, right) => {
                writer.begin_array()?;
                owner.write_borrowed_event(left, writer, admission)?;
                owner.write_borrowed_event(right, writer, admission)?;
                writer.end_array()
            }
        }
    }
}

struct SortBytes<'a, 'w, 's, S: Sink + ?Sized> {
    writer: &'a RefCell<&'w mut Writer<'s, S>>,
    bytes: Vec<u8>,
}

impl<S: Sink + ?Sized> Sink for SortBytes<'_, '_, '_, S> {
    #[implements("FR-120-AC-42", "FR-1051-AC-43")]
    fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), Error> {
        let mut writer = self.writer.borrow_mut();
        writer.admit_work(WorkKind::DocumentVisit, bytes.len())?;
        writer.admit_initialized(InitializedKind::WriterBuffer, bytes.len())?;
        writer.reserve_list(&mut self.bytes, bytes.len())?;
        self.bytes.extend_from_slice(bytes);
        Ok(())
    }
}

struct SortAdmission<'a, 'w, 's, S: Sink + ?Sized> {
    writer: &'a RefCell<&'w mut Writer<'s, S>>,
    refused: &'a RefCell<Option<Error>>,
}

impl<S: Sink + ?Sized> Reservation for SortAdmission<'_, '_, '_, S> {
    #[implements("FR-120-AC-42", "FR-1051-AC-43")]
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.request(ReservationRequest::Capacity { bytes })
    }

    #[implements("FR-120-AC-42", "FR-1051-AC-43")]
    fn request(&mut self, request: ReservationRequest) -> Result<(), ReservationDenied> {
        let mut writer = self.writer.borrow_mut();
        let result = match request {
            ReservationRequest::Capacity { bytes } => writer.reserve(bytes),
            ReservationRequest::Work { kind, units } => writer.admit_work(kind, units),
            ReservationRequest::Initialized { kind, bytes } => {
                writer.admit_initialized(kind, bytes)
            }
            _ => Err(Error::ReservationDenied { requested: 0 }),
        };
        result.map_err(|error| {
            let mut refused = self.refused.borrow_mut();
            if refused.is_none() {
                *refused = Some(error);
            }
            ReservationDenied
        })
    }
}

/// Only key-order scratch is retained, charged before its first allocation.
#[implements("FR-120-AC-42", "FR-1051-AC-43")]
fn key_bytes<S: Sink + ?Sized>(
    key: MemoryKey<'_>,
    limits: Limits,
    original: &mut Writer<'_, S>,
    admission: &mut EncodeAdmission<'_>,
) -> Result<Vec<u8>, Error> {
    let original = RefCell::new(original);
    let refused = RefCell::new(None);
    let mut output = SortBytes {
        writer: &original,
        bytes: Vec::new(),
    };
    let result = {
        let mut reservation = SortAdmission {
            writer: &original,
            refused: &refused,
        };
        let mut writer = Writer::with_reservation(&mut output, limits, &mut reservation);
        key.write(&mut writer, admission)
            .and_then(|()| writer.finish().map(|_| ()))
    };
    if let Some(error) = refused.into_inner() {
        return Err(error);
    }
    result?;
    Ok(output.bytes)
}

#[implements("FR-120-AC-42", "FR-1051-AC-43")]
fn ordered_rows<'a, T: Copy, S: Sink + ?Sized>(
    mut rows: impl Iterator<Item = (MemoryKey<'a>, T)>,
    limits: Limits,
    writer: &mut Writer<'_, S>,
    admission: &mut EncodeAdmission<'_>,
) -> Result<Vec<(Vec<u8>, MemoryKey<'a>, T)>, Error> {
    let mut ordered = Vec::new();
    loop {
        writer.admit_work(WorkKind::DocumentVisit, 1)?;
        let Some((key, value)) = rows.next() else {
            break;
        };
        let bytes = key_bytes(key, limits, writer, admission)?;
        writer.admit_initialized(
            InitializedKind::EncodeTask,
            std::mem::size_of::<(Vec<u8>, MemoryKey<'a>, T)>(),
        )?;
        writer.reserve_list(&mut ordered, 1)?;
        ordered.push((bytes, key, value));
    }
    sort_admitted(
        &mut ordered,
        |left, right| left.0.len().min(right.0.len()).saturating_add(1),
        |left, right| left.0.cmp(&right.0),
        writer,
    )?;
    Ok(ordered)
}

/// Preserve the existing stable RFC8785 key ordering without an Enc tree.
#[implements("FR-120-AC-42", "FR-1051-AC-43")]
pub(in super::super) fn write_map<'a, T: Copy, S: Sink + ?Sized>(
    rows: impl Iterator<Item = (MemoryKey<'a>, T)>,
    limits: Limits,
    writer: &mut Writer<'_, S>,
    admission: &mut EncodeAdmission<'_>,
    mut write_value: impl FnMut(T, &mut Writer<'_, S>, &mut EncodeAdmission<'_>) -> Result<(), Error>,
) -> Result<(), Error> {
    writer.begin_object()?;
    writer.name("entries")?;
    writer.begin_array()?;
    for (_, key, value) in ordered_rows(rows, limits, writer, admission)? {
        writer.admit_work(WorkKind::DocumentVisit, 1)?;
        writer.begin_object()?;
        writer.name("key")?;
        key.write(writer, admission)?;
        writer.name("value")?;
        write_value(value, writer, admission)?;
        writer.end_object()?;
    }
    writer.end_array()?;
    writer.name("type")?;
    writer.string("map")?;
    writer.end_object()
}

/// The existing event/edge set order uses the same admitted key comparator.
#[implements("FR-120-AC-42", "FR-1051-AC-43")]
pub(in super::super) fn write_sorted<'a, S: Sink + ?Sized>(
    values: impl Iterator<Item = MemoryKey<'a>>,
    limits: Limits,
    writer: &mut Writer<'_, S>,
    admission: &mut EncodeAdmission<'_>,
) -> Result<(), Error> {
    writer.begin_array()?;
    for (_, key, ()) in ordered_rows(values.map(|key| (key, ())), limits, writer, admission)? {
        writer.admit_work(WorkKind::DocumentVisit, 1)?;
        key.write(writer, admission)?;
    }
    writer.end_array()
}

#[cfg(test)]
pub(in super::super) mod tests {
    use super::*;
    use ix_trace_rs::trace;

    /// What a writer admission charged.
    #[derive(Clone, Copy, Debug, Eq, PartialEq)]
    pub(in super::super::super) enum ChargeKind {
        /// Discrete writer work units.
        Work,
        /// Writer bytes.
        Storage,
    }

    /// The first admission the ledger refused.
    #[derive(Clone, Copy, Debug, Eq, PartialEq)]
    pub(in super::super::super) struct Unpaid {
        pub(in super::super::super) kind: ChargeKind,
        pub(in super::super::super) amount: u128,
    }

    /// The work and bytes a ledger admitted.
    #[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
    pub(in super::super::super) struct Paid {
        pub(in super::super::super) work: u64,
        pub(in super::super::super) storage: u64,
    }

    /// A writer admission ledger over a work and a byte bound that keeps
    /// its first refusal: the canonical writer's reservation protocol is
    /// observed through it.
    pub(in super::super::super) struct Ledger {
        limits: Paid,
        paid: Paid,
        unpaid: Option<Unpaid>,
    }

    impl Ledger {
        /// The work and bytes admitted so far.
        pub(in super::super::super) fn consumed(&self) -> Paid {
            self.paid
        }

        /// The first refused admission.
        pub(in super::super::super) fn first_unpaid(&self) -> Option<Unpaid> {
            self.unpaid
        }

        /// Admit `amount` of `kind`, or record the first refusal.
        pub(in super::super::super) fn charge(
            &mut self,
            kind: ChargeKind,
            amount: u128,
        ) -> Result<(), ReservationDenied> {
            if self.unpaid.is_some() {
                return Err(ReservationDenied);
            }
            let (paid, limit) = match kind {
                ChargeKind::Work => (&mut self.paid.work, self.limits.work),
                ChargeKind::Storage => (&mut self.paid.storage, self.limits.storage),
            };
            match u64::try_from(u128::from(*paid) + amount) {
                Ok(next) if next <= limit => {
                    *paid = next;
                    Ok(())
                }
                _ => {
                    self.unpaid = Some(Unpaid { kind, amount });
                    Err(ReservationDenied)
                }
            }
        }
    }

    /// The fixture supplies one original admission ledger to every writer event.
    pub(in super::super::super) struct Owner(pub Ledger);

    impl Owner {
        pub(in super::super::super) fn new(work: u64, storage: u64) -> Self {
            Self(Ledger {
                limits: Paid { work, storage },
                paid: Paid::default(),
                unpaid: None,
            })
        }

        fn charge(&mut self, kind: ChargeKind, amount: u128) -> Result<(), ReservationDenied> {
            self.0.charge(kind, amount)
        }
    }

    impl Reservation for Owner {
        fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
            self.charge(ChargeKind::Storage, bytes as u128)
        }

        fn request(&mut self, request: ReservationRequest) -> Result<(), ReservationDenied> {
            match request {
                ReservationRequest::Capacity { bytes }
                | ReservationRequest::Initialized { bytes, .. } => self.reserve(bytes),
                ReservationRequest::Work { units, .. } => {
                    self.charge(ChargeKind::Work, units as u128)
                }
                _ => Err(ReservationDenied),
            }
        }
    }

    #[test]
    #[trace("FR-1051-AC-43", "FR-120-AC-42")]
    fn memory_sort_bytes_are_admitted_before_their_first_allocation() {
        // Every public Writer admission first charges WriterVisit(1). The
        // one-unit case reaches SortBytes' DocumentVisit(10); zero units
        // retain that earlier native refusal instead of skipping it.
        for (work, storage, expected_request, consumed_work, unpaid_amount) in [
            (
                0,
                1_000_000,
                ReservationRequest::Work {
                    kind: WorkKind::WriterVisit,
                    units: 1,
                },
                0,
                1,
            ),
            (
                1,
                1_000_000,
                ReservationRequest::Work {
                    kind: WorkKind::DocumentVisit,
                    units: 10,
                },
                1,
                10,
            ),
            (
                1_000_000,
                0,
                ReservationRequest::Initialized {
                    kind: InitializedKind::WriterBuffer,
                    bytes: 10,
                },
                12,
                10,
            ),
        ] {
            let mut owner = Owner::new(work, storage);
            let mut destination = Vec::new();
            {
                let mut writer =
                    Writer::with_reservation(&mut destination, Limits::new(1_000_000), &mut owner);
                let original = RefCell::new(&mut writer);
                let mut scratch = SortBytes {
                    writer: &original,
                    bytes: Vec::new(),
                };
                let error = scratch
                    .write_bytes(b"native-key")
                    .expect_err("the original owner refuses the first unpaid sort charge");
                match error {
                    Error::AdmissionDenied { request } => assert_eq!(request, expected_request),
                    other => panic!("expected the exact native admission refusal, got {other:?}"),
                }
                assert_eq!(
                    scratch.bytes.capacity(),
                    0,
                    "the unpaid sort bytes allocate nothing"
                );
                assert!(scratch.bytes.is_empty());
            }
            assert!(destination.is_empty());
            let unpaid = owner
                .0
                .first_unpaid()
                .expect("the original owner retains its first denial");
            assert_eq!(
                unpaid.kind,
                if storage != 0 {
                    ChargeKind::Work
                } else {
                    ChargeKind::Storage
                }
            );
            assert_eq!(unpaid.amount, unpaid_amount);
            assert_eq!(owner.0.consumed().work, consumed_work);
            assert_eq!(owner.0.consumed().storage, 0);
        }
    }

    #[test]
    #[trace("FR-120-AC-42", "FR-1051-AC-43")]
    fn existing_sc_writer_keeps_the_native_work_denial_typed() {
        use crate::simulation::protocol::{MemoryModel, Sc};
        let mut owner = Owner::new(0, 1_000_000);
        let mut output = Vec::new();
        {
            let mut writer =
                Writer::with_reservation(&mut output, Limits::new(1_000_000), &mut owner);
            let identity = filament_semantic_value::identity_limits::IdentityLimits {
                input_bytes: 1_000_000,
            };
            assert!(matches!(
                Sc.write_component_into(&Sc.initial(), identity, &mut writer),
                Err(crate::simulation::model::ModelKeyError::Unsupported(
                    super::ADMISSION_REFUSED
                ))
            ));
        }
        assert_eq!(owner.0.consumed().work, 0);
        assert_eq!(owner.0.consumed().storage, 0);
        assert_eq!(
            owner.0.first_unpaid().unwrap().kind,
            ChargeKind::Work
        );
        assert_eq!(output.capacity(), 0);
    }
}
