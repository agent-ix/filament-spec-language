// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker zone views over the shared native timed fixture.

use fsl_replay_base::test_support::prelude::*;

pub(crate) fn copy_stored_zone(zone: &fsl_replay::StoredZone) -> fsl_replay::StoredZone {
    fsl_replay::StoredZone::new(
        zone.dim(),
        zone.bounds()
            .iter()
            .map(|bound| {
                bound
                    .as_ref()
                    .map(|(value, strict)| (value.fixture_copy(), *strict))
            })
            .collect(),
    )
    .expect("a fixture matrix")
}

/// Copy an engine's certificate under fixture bounds for independent mutations.
pub(crate) fn copy_certificate<O>(
    certificate: &fsl_replay::StoredZoneCertificate<O>,
) -> fsl_replay::StoredZoneCertificate<O>
where
    O: Clone + fsl_replay_certificate_check::certificate::zone_certificate::ZoneObligation,
{
    let copied =
        fsl_replay::read_stored_certificate(certificate, &crate::route::TestRoot::new().exec())
            .unwrap_or_else(|error| std::panic::panic_any(error));
    fsl_replay::StoredZoneCertificate {
        obligation: copied.obligation,
        scale: copied.scale,
        lu_bounds: copied.lu_bounds,
        nodes: copied
            .nodes
            .into_iter()
            .zip(&certificate.nodes)
            .map(|(node, original)| fsl_replay::CertNode {
                state_key: node.state_key,
                automaton_state: node.automaton_state,
                zone: copy_stored_zone(&original.zone),
                locked: node.locked,
                product: node.product,
            })
            .collect(),
        edges: copied.edges,
        initials: copied.initials,
        components: copied.components,
        non_zeno: copied.non_zeno,
        divergence: copied.divergence,
        admitted: copied.admitted,
        state_graph: copied.state_graph,
        refinement: copied.refinement,
        task_product: copied.task_product,
    }
}

/// The checker's reading of `zone`, as stored.
pub(crate) fn zone_of(zone: &fsl_replay::StoredZone) -> fsl_replay::Zone {
    let root = crate::route::TestRoot::new();
    fsl_replay::Zone::from_stored_bounds(
        zone.dim(),
        zone.bounds().iter().map(|bound| {
            bound
                .as_ref()
                .map(|(value, strict)| (value.fixture_copy(), *strict))
        }),
        &root.exec(),
    )
    .unwrap_or_else(|error| std::panic::panic_any(error))
}

/// The stored matrix of `zone`.
pub(crate) fn stored_of(zone: &fsl_replay::Zone) -> fsl_replay::StoredZone {
    let dim = zone.dim();
    let root = crate::route::TestRoot::new();
    let ctx = root.exec();
    let bounds = (0..dim * dim)
        .map(|at| {
            zone.bound(at / dim, at % dim, &ctx)
                .unwrap_or_else(|error| std::panic::panic_any(error))
        })
        .collect();
    fsl_replay::StoredZone::new(dim, bounds).expect("a matrix")
}

/// `zone` after `edit` has changed the checker's reading of it.
pub(crate) fn edit_zone(
    zone: &mut fsl_replay::StoredZone,
    edit: impl FnOnce(&mut fsl_replay::Zone),
) {
    let mut read = zone_of(zone);
    edit(&mut read);
    *zone = stored_of(&read);
}
