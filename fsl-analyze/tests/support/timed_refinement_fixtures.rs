// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fixtures of the timed_refinement tests that other binaries use. A binary that does not hold those tests loads this file as `crate::timed_refinement`.

use crate::timed_world::document;
use crate::timed_world::refining;
use crate::timed_world::renamed_package;
use crate::timed_world::Refining;
use crate::timed_world::DENSE;
use fsl_analyze::zone_check::TimedRefinementRequest;
use fsl_analyze::zone_check::ZoneCheckLimits;
use fsl_replay::CertifiedItem;
use fsl_replay::ZoneCertificateRequest;
use fsl_route::deadlock::ItemObligation;
use fsl_route::deadlock::ObligationKind;
use fsl_route::reductions::ObligationReductions;

/// The subject every refinement obligation of these tests names.
pub(crate) const SUBJECT: &str = "timed-refinement";

/// `world`'s one refinement.
pub(crate) fn the_refinement(world: &Refining) -> fsl_replay::SourceRefinement<'_> {
    let graph = world.package.checker_record();
    let [refinement] = graph.checked().refinements() else {
        panic!("one refinement");
    };
    fsl_replay::SourceRefinement::new(refinement, &graph.refinement_facts()[0])
}

/// The obligation of `world`'s one refinement item (FR-144). A refinement
/// with no record (one the v2 writer does not emit) names a fixed
/// occurrence: only a proof's certificate reads it.
pub(crate) fn obligation(world: &Refining) -> ItemObligation<serde_json::Value> {
    let unrecorded = || {
        filament_semantic_value::provenance::OccurrenceKey::new(
            crate::fixture_ids::node_key([0]),
            fsl_replay_base::test_support::fixture_origin("declaration", 0),
        )
    };
    ItemObligation {
        subject: serde_json::Value::String(SUBJECT.to_owned()),
        kind: ObligationKind::Refinement {
            occurrence: the_refinement(world)
                .facts()
                .requirement_occurrence()
                .cloned()
                .unwrap_or_else(unrecorded),
            abstract_initial: world.abstract_initials.iter().cloned().collect(),
        },
        reductions: ObligationReductions::default(),
    }
}

/// EN-6's request for the safety half of `world`'s one refinement.
pub(crate) fn safety_request(world: &Refining) -> TimedRefinementRequest<'_, serde_json::Value> {
    TimedRefinementRequest {
        obligation: obligation(world),
        refinement: the_refinement(world),
        concrete: world.concrete_request(),
        abstract_package: &world.package,
        abstract_initial: world.abstract_initials.clone(),
        limits: ZoneCheckLimits::default(),
    }
}

/// A timed abstract `A` and an untimed concrete `M`, with the abstract
/// clock guard supplied by the caller.
pub(crate) fn free_delay_world(abstract_guard: &str) -> Refining {
    let abstract_model = renamed_package(
        &document(&["y"], &[("send", &["inflight"])]),
        "test/abstract",
    );
    let concrete = document(&[], &[("send", &["inflight"])]);
    let time_source = DENSE.replace("time M dense unit ms;", "time A dense unit ms;");
    refining(
        &abstract_model,
        &concrete,
        &format!(
            "{time_source}post ASend using v on A::Call::send {{ self.inflight }}\n\
             pre ASendable using v on A::Call::send {{ {abstract_guard} }}\n\
             pre MSend using v on M::Call::send {{ true }}\n\
             post MSent using v on M::Call::send {{ self.inflight }}\n{}",
            refinement("self.inflight")
        ),
    )
    .unwrap_or_else(|refusals| panic!("{refusals:?}"))
}

/// FR-245's request for checking a certificate of `world`'s one refinement.
pub(crate) fn certificate_request<'a>(
    world: &'a Refining,
    provision: &'a fsl_package_base::PackageProvision,
    abstract_package: fsl_replay::AbstractPackageProvision,
) -> ZoneCertificateRequest<'a> {
    let concrete = world.concrete_request();
    ZoneCertificateRequest {
        identity: fsl_eval::simulation::model::ModelSystem::new(
            concrete.clone(),
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("the original concrete timed model admits")
        .identity_limits(),
        subject: fsl_replay::checked_subject(&concrete, Vec::new())
            .expect("the zone subject names its package"),
        package_provision: Ok(Some(provision)),
        model: "M",
        max_clocks: fsl_eval::simulation::model::DEFAULT_MAX_CLOCKS,
        item: CertifiedItem::Refinement {
            refinement: the_refinement(world),
            abstract_package: Ok(Box::new(abstract_package)),
            abstract_initial: &world.abstract_initials,
        },
    }
}

/// Both roles of this refinement name the same emitted package.
pub(crate) fn refinement_provisions(
    world: &Refining,
) -> (
    fsl_package_base::PackageProvision,
    fsl_replay::AbstractPackageProvision,
) {
    let concrete = world.concrete_request();
    let package = &world.package;
    let limits = concrete.limits.emit;
    let selections = fsl_replay::spine::request_model_selections(package)
        .expect("the abstract package clock selections are available");
    let provision =
        fsl_package::provide_package(package, &selections, limits, &filament_exact::Cancel::new())
            .expect("the abstract package provision is available");
    let fsl_package_base::AnalysisEmission::Complete(emission) = &provision.emission else {
        panic!("the abstract package provision emits the package")
    };
    let identity = fsl_semantics::library::LibraryName::new(emission.package().name())
        .expect("the abstract package has a library identity");
    let mut admitted = fsl_package::AdmittedPackages::default();
    let join_bounds = fsl_replay_base::test_support::fixture_bounds();
    let (_, join_storage) = limits.read_limits().execution_resources(join_bounds.cancel());
    fsl_package::test_support::read_import_view(
        emission.package(),
        emission.artifact_identity().clone(),
        identity.clone(),
        concrete.packages,
        &mut admitted,
        limits.read_limits(),
        &provision.closure,
        join_bounds,
        &join_storage,
    )
    .expect("the abstract package import view reads back");
    let admitted_package = admitted
        .package(&identity)
        .expect("the abstract package is admitted");
    let identities = fsl_package::identity_rows(
        emission,
        admitted_package,
        join_bounds,
        &join_storage,
    )
        .expect("the abstract package identity rows read");
    let equality = fsl_package::equality_witness(
        emission,
        admitted_package,
        join_bounds,
        &join_storage,
    )
        .expect("the abstract package equality rows read");
    let supply = fsl_replay::AbstractModelJoinSupply {
        identities,
        equality,
    };
    let abstract_package = fsl_replay::AbstractPackageProvision {
        package: emission.package().clone(),
        artifact_identity: emission.artifact_identity().clone(),
        join_supply: supply,
    };
    (provision, abstract_package)
}

/// The refinement of `A` by `M` with the field row `inflight = {row}`.
pub(crate) fn refinement(row: &str) -> String {
    format!(
        "refinement Timed using inf abstract A concrete M {{\n\
         population A::calls from M::calls;\n\
         object A::Call from M::Call {{ phase = self.phase; inflight = {row}; late = self.late; retried = self.retried; }}\n\
         step M::Call::send -> A::Call::send(self);\n\
         }}\n"
    )
}
