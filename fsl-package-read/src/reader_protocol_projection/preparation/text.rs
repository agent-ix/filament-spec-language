// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original native Text admission under the actual preparation owner.

use ix_trace_rs::implements;

use crate::wire_id::WireGraphPreparationError;
use filament_exact::{
    admit_text_reserved, Meter, Reservation, ReservationDenied, Text, TextPayload,
    TextPayloadError, TextReservationError, TextType, ValueRetention,
};

use super::caller::{AdmissionStopped, ReaderProvision};

struct Storage<'a>(&'a dyn ReaderProvision);

/// Scalar conversion limits used by ordinary checked text literals. The
/// invocation's own ledger still funds preparation and payload ownership.
#[implements("FR-940-AC-85")]
pub(in crate::reader_protocol_projection) fn literal_meter() -> Meter {
    Meter::new(filament_exact::ScalarLimits {
        integer_bits: u64::MAX,
        decimal_digits: u64::MAX,
        scale_expansion: u64::MAX,
        text_input_bytes: u64::MAX,
        text_scalars: u64::MAX,
        normalized_scalars: u64::MAX,
        unit_edges: u64::MAX,
        value_occurrences: u64::MAX,
        work_units: u64::MAX,
        result_units: u64::MAX,
        projection_bytes: 0,
    })
}

impl Reservation for Storage<'_> {
    #[implements("FR-226-AC-13")]
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        // Native capacity permission remains distinct from actual logical UTF8
        // initialization, including writes that reuse reserved spare capacity.
        self.0
            .permit_allocation(bytes)
            .map_err(|_| ReservationDenied)
    }

    #[implements("FR-226-AC-13")]
    fn initialize_payload(
        &mut self,
        retention: ValueRetention,
        bytes: usize,
    ) -> Result<(), ReservationDenied> {
        match retention {
            ValueRetention::Temporary => self.0.work(bytes).map_err(|_| ReservationDenied),
            ValueRetention::Kept => self.0.storage(bytes).map_err(|_| ReservationDenied),
        }
    }
}

#[implements("FR-226-AC-13")]
fn storage_error(original: TextReservationError, caller: &dyn ReaderProvision) -> AdmissionStopped {
    match original {
        TextReservationError::Denied => AdmissionStopped,
        original @ TextReservationError::Allocation { .. } => {
            caller.fail(WireGraphPreparationError::TextStorage(original).into())
        }
    }
}

/// The checked literal lends runtime UTF8, not authored SourceLiteral spelling.
/// The original factory retains Runtime provenance; no native value is rebuilt
/// from a canonical encoding or a different authored provenance.
#[implements("FR-226-AC-13")]
pub(in crate::reader_protocol_projection) fn construct(
    original: &str,
    text_type: &TextType,
    meter: &mut Meter,
    caller: &dyn ReaderProvision,
) -> Result<Text, AdmissionStopped> {
    // Native from_utf8_reserved validates borrowed bytes and then copies them.
    // Fund both linear passes before the original factory. Scalar decoding/
    // normalization/output/result chargepoints remain in its actual Meter.
    caller.work(original.len())?;
    caller.work(original.len())?;
    let mut storage = Storage(caller);
    let payload = match TextPayload::from_utf8_reserved(original.as_bytes(), &mut storage) {
        Ok(payload) => payload,
        Err(TextPayloadError::Reservation(TextReservationError::Denied)) => {
            return Err(AdmissionStopped)
        }
        Err(original) => {
            return Err(caller.fail(WireGraphPreparationError::TextPayload(original).into()))
        }
    };
    let outcome = admit_text_reserved(payload, text_type, meter, &mut storage)
        .map_err(|original| storage_error(original, caller))?;
    // Move the native Text once. Its optional retained buffer was admitted by
    // actual initialization; None aliases the moved payload and owes no second
    // buffer. The original outcome-to-cause adapter remains authoritative.
    super::super::literal_text_outcome(outcome, meter)
        .map_err(|original| caller.fail(original.into()))
}
