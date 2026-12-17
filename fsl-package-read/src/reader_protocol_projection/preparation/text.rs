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

#[cfg(test)]
mod tests {
    use super::{construct, literal_meter};
    use crate::reader_protocol_projection::preparation::caller::PreparationCaller;
    use crate::reader_protocol_projection::preparation::text_support::Input;
    use crate::BareProtocolPreparationError;
    use filament_exact::{Cancel, Meter, ScalarLimits, TextProfile, TextType};
    use fsl_foundation::budget::DiagnosticBudget;
    use ix_trace_rs::trace;

    fn limits(work_units: u64) -> ScalarLimits {
        ScalarLimits {
            integer_bits: u64::MAX,
            decimal_digits: u64::MAX,
            scale_expansion: u64::MAX,
            text_input_bytes: u64::MAX,
            text_scalars: u64::MAX,
            normalized_scalars: u64::MAX,
            unit_edges: u64::MAX,
            value_occurrences: u64::MAX,
            work_units,
            result_units: u64::MAX,
            projection_bytes: 0,
        }
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn package_reader_text_uses_work_for_temporary_normalization_and_storage_for_result() {
        let text_type = TextType::new(0, 100, TextProfile::Nfd).expect("native text bounds");
        let cancel = Cancel::new();
        let budget = DiagnosticBudget::new(100, limits(5), &cancel);
        let mut caller_meter = Meter::new(limits(100));
        let mut input = Input::new(&budget);
        let caller = PreparationCaller::new(&mut input, &mut caller_meter);
        let mut text_meter = literal_meter();

        let result = construct("é", &text_type, &mut text_meter, &caller);

        assert!(
            result.is_err(),
            "NFD temporary initialization exceeds work=5 after the source passes"
        );
        assert!(matches!(
            caller.take_failure(),
            Some(BareProtocolPreparationError::Identity(
                crate::wire_id::WireGraphPreparationError::Denied
            ))
        ));
        let usage = budget.usage();
        assert_eq!(
            usage.retained_bytes, 2,
            "the source payload remains retained despite the temporary initialization denial"
        );
        drop(caller);
        assert!(
            input.stopped().is_some(),
            "the original owner records work denial"
        );
        assert_eq!(
            input.permissions(),
            1,
            "temporary reservation permission was granted before work denial"
        );

        let cancel = Cancel::new();
        let budget = DiagnosticBudget::new(5, limits(100), &cancel);
        let mut caller_meter = Meter::new(limits(100));
        let mut input = Input::new(&budget);
        let caller = PreparationCaller::new(&mut input, &mut caller_meter);
        let mut text_meter = literal_meter();
        let result = match construct("é", &text_type, &mut text_meter, &caller) {
            Ok(text) => text,
            Err(_) => panic!("five retained bytes suffice when temporary bytes use work"),
        };
        assert_eq!(result.payload().as_str(), "é");
        assert_eq!(result.retained(), "e\u{301}");
        assert_eq!(budget.usage().retained_bytes, 5);
        assert!(input.stopped().is_none());
        assert!(
            input.permissions() > 0,
            "physical reservation permission is independently admitted"
        );
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn package_reader_text_retained_storage_denial_keeps_first_stop() {
        let text_type = TextType::new(0, 100, TextProfile::Nfd).expect("native text bounds");
        let cancel = Cancel::new();
        let budget = DiagnosticBudget::new(2, limits(100), &cancel);
        let mut caller_meter = Meter::new(limits(100));
        let mut input = Input::new(&budget);
        let caller = PreparationCaller::new(&mut input, &mut caller_meter);
        let mut text_meter = literal_meter();

        let result = construct("é", &text_type, &mut text_meter, &caller);

        assert!(
            result.is_err(),
            "the normalized result needs three retained bytes"
        );
        assert!(matches!(
            caller.take_failure(),
            Some(BareProtocolPreparationError::Identity(
                crate::wire_id::WireGraphPreparationError::Denied
            ))
        ));
        assert_eq!(budget.usage().retained_bytes, 2);
        assert!(budget.usage().work_units > 1);
    }
}
