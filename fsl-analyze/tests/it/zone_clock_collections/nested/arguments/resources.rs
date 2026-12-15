// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exercise the caller-funded carrier with the same genuine source transitions.

use super::*;
use filament_exact::{CancelCause, IntegerDecimalBudget, Reservation, ReservationDenied};
use fsl_eval::simulation::model::ModelKeyError;
use fsl_replay::{ReferenceCodecError, ZoneCertificateReferenceError};

#[derive(Default)]
struct Budget {
    previous: usize,
    path_bytes: Option<usize>,
    cancel: Option<Cancel>,
}

impl Reservation for Budget {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        // Scope::enter_member reserves "/" and room for an escaped path name
        // immediately before the resolved selectors are admitted as an array.
        if self.previous == 1 + 2 * "path".len() && self.path_bytes == Some(bytes) {
            if let Some(cancel) = &self.cancel {
                cancel.cancel(CancelCause::Requested);
            } else {
                return Err(ReservationDenied);
            }
        }
        self.previous = bytes;
        Ok(())
    }
}

impl IntegerDecimalBudget for Budget {
    fn work(&mut self, _: u64) -> Result<(), ReservationDenied> {
        Ok(())
    }
}

pub(super) fn check(
    world: &World,
    timed: &TimedSystem<'_, '_>,
    certificate: &Certificate,
    wire: &Value,
    edge: usize,
) {
    let mut joins = fsl_package::NativeJoinBudget::new(10_000_000, 10_000_000);
    let catalog = fsl_package::ReferenceCatalog::from_checked_model(
        &world.package,
        timed.system().reference_model(),
        &mut joins,
    )
    .unwrap();
    let system = timed.system();
    let source = &certificate.nodes[certificate.edges[edge].from];
    let state = system
        .restore_state_key_for_reconstruction(source.state_key.as_bytes(), system.identity_limits())
        .unwrap();
    let observation = system.observe(state.state()).unwrap();
    let codec = fsl_replay::ReferenceCodec::new(&catalog, system)
        .unwrap()
        .with_observation(&observation)
        .unwrap();
    let limits = filament_canonical::Limits::new(1 << 20);
    let mut budget = Budget::default();
    let cancel = Cancel::new();
    let mut scope = codec.scope(&mut budget, &cancel, usize::MAX, limits);
    let encoded = certificate
        .to_wire_with_references(json!({}), Some(timed), &mut scope)
        .unwrap();
    assert_eq!(&encoded, wire);
    let (read, _) = Certificate::from_wire_with_references(
        wire,
        certificate.obligation.clone(),
        Some(timed),
        &mut scope,
    )
    .unwrap();
    assert_verdict(
        &verdict_within(world, NonZeroU64::MIN, &read),
        &ZoneCertificateVerdict::Accepted,
    );
    let path = wire["edges"][edge]["transition"]["arguments"][0]["path"]
        .as_array()
        .unwrap();
    if path.len() == 1 {
        return;
    }
    for interrupt in [false, true] {
        let cancel = Cancel::new();
        let mut budget = Budget {
            path_bytes: Some(std::mem::size_of_val(path.as_slice())),
            cancel: interrupt.then(|| cancel.clone()),
            ..Budget::default()
        };
        let mut scope = codec.scope(&mut budget, &cancel, usize::MAX, limits);
        let error = Certificate::from_wire_with_references(
            wire,
            certificate.obligation.clone(),
            Some(timed),
            &mut scope,
        )
        .unwrap_err();
        let ZoneCertificateReferenceError::Reference(ReferenceCodecError::Key { pointer, source }) =
            error
        else {
            panic!("expected a typed selector stop, got {error:?}");
        };
        assert_eq!(
            pointer,
            format!("/edges/{edge}/transition/arguments/0/path")
        );
        assert_eq!(
            source,
            if interrupt {
                ModelKeyError::Cancelled(CancelCause::Requested)
            } else {
                ModelKeyError::Denied
            }
        );
    }
}
