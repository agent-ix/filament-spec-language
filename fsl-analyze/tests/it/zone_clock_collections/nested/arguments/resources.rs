// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exercise the caller-funded carrier with the same genuine source transitions.

use super::*;
use filament_exact::{PhysicalStop, Stop, StorageBudget, StorageClass};
use fsl_eval::simulation::model::ModelKeyError;
use fsl_replay::{ReferenceCodecError, ZoneCertificateReferenceError};
use fsl_replay_base::reference_budget::ReferenceResources;

pub(super) fn check(
    world: &World,
    timed: &TimedSystem<'_, '_>,
    certificate: &Certificate,
    wire: &Value,
    edge: usize,
    clock: usize,
) {
    let fixture = FixtureContext::new();
    let catalog = fsl_package::ReferenceCatalog::from_checked_model(
        &world.package,
        timed.system().reference_model(),
        fixture.bounds(),
        fixture.storage(),
    )
    .unwrap();
    let system = timed.system();
    let root = crate::route::TestRoot::new();
    let ctx = root.exec();
    let source = &certificate.nodes[certificate.edges[edge].from];
    let state = system
        .restore_state_key_for_reconstruction(
            source.state_key.as_bytes(),
            system.identity_limits(),
            &ctx,
        )
        .unwrap_or_else(|stop| std::panic::panic_any(stop));
    let observation = system
        .observe(state.state(), &ctx)
        .unwrap_or_else(|stop| std::panic::panic_any(stop));
    let codec = fsl_replay::ReferenceCodec::new(&catalog, system)
        .unwrap()
        .with_observation(&observation)
        .unwrap();
    let limits = filament_canonical::Limits::new(1 << 20);
    let fixture = FixtureContext::new();
    let mut scope = codec.scope(
        ReferenceResources::new(fixture.bounds(), fixture.storage()),
        usize::MAX,
        limits,
    );
    let encoded = certificate
        .to_wire_with_references(json!({}), Some((timed, &ctx)), &mut scope)
        .unwrap();
    assert_eq!(&encoded, wire);
    let (read, _) = Certificate::from_wire_with_references(
        wire,
        certificate.obligation.clone(),
        Some((timed, &ctx)),
        &mut scope,
    )
    .unwrap();
    assert_verdict(
        &verdict_within(world, NonZeroU64::MIN, &read),
        &ZoneCertificateVerdict::Accepted,
    );
    assert_eq!(
        read.edges[edge].transition.as_ref().unwrap().arguments(),
        certificate.edges[edge]
            .transition
            .as_ref()
            .unwrap()
            .arguments()
    );
    let path = wire["edges"][edge]["transition"]["arguments"][clock]["path"]
        .as_array()
        .unwrap();
    if path.len() == 1 {
        let mut grouped = wire.clone();
        let args = grouped["edges"][edge]["transition"]["arguments"]
            .as_array_mut()
            .unwrap();
        args[clock..].rotate_left(1);
        let result = Certificate::from_wire_with_references(
            &grouped,
            certificate.obligation.clone(),
            Some((timed, &ctx)),
            &mut scope,
        );
        assert!(
            matches!(&result,
                Err(ZoneCertificateReferenceError::Wire(ZoneCertificateWireError::Shape(error)))
                    if error.reason == TaskProductShapeReason::NotCanonical
                        && error.pointer == format!("/edges/{edge}/transition/arguments/{clock}")),
            "{result:?}"
        );
    } else {
        source_transition_stops_under_bounds(&codec, &wire["edges"][edge]["transition"]);
    }
}

fn source_transition_stops_under_bounds(
    codec: &fsl_replay::ReferenceCodec<'_, '_, '_>,
    transition: &Value,
) {
    let limits = filament_canonical::Limits::new(1 << 20);
    let live = FixtureContext::new();
    let limited = StorageBudget::new(StorageClass::Builder, 1);
    let mut scope = codec.scope(
        ReferenceResources::new(live.bounds(), &limited),
        usize::MAX,
        limits,
    );
    let refused = scope.restore_task_transition(transition).unwrap_err();
    assert!(
        matches!(
            refused,
            ReferenceCodecError::Key {
                source: ModelKeyError::Stopped(Stop::Physical(PhysicalStop::WorkspaceLimit {
                    class: StorageClass::Builder,
                    bound: 1,
                    ..
                })),
                ..
            }
        ),
        "{refused:?}"
    );

    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Requested);
    let interrupted = FixtureContext::new().with_cancel(cancel);
    let mut scope = codec.scope(
        ReferenceResources::new(interrupted.bounds(), interrupted.storage()),
        usize::MAX,
        limits,
    );
    let refused = scope.restore_task_transition(transition).unwrap_err();
    assert!(
        matches!(
            refused,
            ReferenceCodecError::Key {
                source: ModelKeyError::Stopped(Stop::Cancelled {
                    cause: CancelCause::Requested
                }),
                ..
            }
        ),
        "{refused:?}"
    );
}
