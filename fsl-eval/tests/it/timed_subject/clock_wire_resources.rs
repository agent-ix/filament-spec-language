// SPDX-License-Identifier: AGPL-3.0-or-later
//! The borrowed source clock spelling retains the established clock identity.

use super::*;
use filament_canonical::{Encode, Error, Limits, Sink, Writer};

struct Clock<'a, 's, 'm> {
    source: &'a TimedSystem<'s, 'm>,
    place: usize,
}

impl Encode for Clock<'_, '_, '_> {
    fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        self.source.encode_clock_place(self.place, writer)
    }
}

#[trace("FR-277-AC-13")]
#[test]
fn reference_scalar_clock_writer_matches_original_source_identity_and_limits() {
    let world = world(&rpc_unit(4, ""));
    let system = system(&world);
    let timed = TimedSystem::new(&system, "M", &crate::ctx()).expect("the authentic timed source");
    assert!(!timed.places().is_empty());
    for place in 0..timed.places().len() {
        let original = timed
            .clock_place_identity(place)
            .expect("source clock identity");
        let clock = Clock {
            source: &timed,
            place,
        };
        let size = u64::try_from(original.len()).unwrap();
        assert_eq!(
            filament_canonical::to_vec(&clock, Limits::new(size)).unwrap(),
            original.as_bytes()
        );
        assert!(matches!(
            filament_canonical::to_vec(&clock, Limits::new(size - 1)),
            Err(Error::Limit(_))
        ));
        struct Deny;
        impl filament_canonical::Reservation for Deny {
            fn reserve(&mut self, _: usize) -> Result<(), filament_canonical::ReservationDenied> {
                Err(filament_canonical::ReservationDenied)
            }
        }
        let mut output = Vec::new();
        let mut deny = Deny;
        let mut writer = Writer::with_reservation(&mut output, Limits::new(size), &mut deny);
        assert!(matches!(
            clock.encode_into(&mut writer),
            Err(Error::ReservationDenied { .. })
        ));
        assert!(
            output.is_empty(),
            "denial precedes a visible source identity"
        );
    }
}
