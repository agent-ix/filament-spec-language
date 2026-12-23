// SPDX-License-Identifier: AGPL-3.0-or-later
//! Live storage admission for an authentic protocol input graph.

use filament_contract_model::{CheckedNativeTraversalBudget, CheckedPackageV2};
use filament_exact::{Bounds, CancelCause, PhysicalStop, Stop, StorageBudget};
use fsl_eval::simulation::model::{PackageModelInput, PendingPackageForm};
use fsl_package::{BarePackage, V2ReadLimits};
use fsl_package_base::wire_id::{NativeWireGraphError, WireGraph};
use fsl_replay_base::test_support::prelude::FixtureContext;
use fsl_semantics::model::intake::ModelPackageInput;
use ix_trace_rs::trace;

fn with_protocol(
    check: impl FnOnce(
        &CheckedPackageV2,
        &fsl_package::BarePackage<'_>,
        &fsl_semantics::model::intake::ModelPackageInput,
        &[u8],
    ),
) {
    let fixture = FixtureContext::new();
    let documents = crate::litmus::Documents::new();
    let checked = crate::litmus::package_called(
        "analyze-unit",
        &super::sb_unit(&super::sb_run("", "release", "acquire")),
    );
    let emission = fsl_package::emit(
        &checked,
        &fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture())
            .through_original_operation(),
    )
    .expect("the original protocol emits");
    let admitted = fsl_package::admit_checked_package(
        emission.package().bytes(),
        &documents.packages,
        fsl_package::V2ReadLimits::fixture(),
    )
    .expect("the original bytes strictly admit before input preparation");
    let identities =
        fsl_package::identity_rows(&emission, &admitted, fixture.bounds(), fixture.storage())
            .expect("original identity rows");
    let equality =
        fsl_package::equality_witness(&emission, &admitted, fixture.bounds(), fixture.storage())
            .expect("original equality witness");
    let bare = fsl_package::BarePackage::new(&admitted)
        .with_supply(
            fsl_package::BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("the original supply admits before input preparation");
    check(
        &admitted,
        &bare,
        &documents.packages,
        emission.package().bytes(),
    );
}

fn run(
    package: &CheckedPackageV2,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<WireGraph, NativeWireGraphError<Stop>> {
    let graph = package.resolved_graph();
    WireGraph::try_with_operand_rows_native(
        graph.nodes.iter().map(|node| &node.node_id),
        &graph.operand_rows,
        &mut CheckedNativeTraversalBudget::new(bounds, storage),
    )
}

fn assert_storage_stop(
    failure: &fsl_package::input_preparation::InputPreparationFailure,
    bound: u64,
) {
    assert!(
        matches!(
            failure.stop(),
            Some(Stop::Physical(PhysicalStop::WorkspaceLimit {
                bound: actual,
                ..
            })) if *actual == bound
        ),
        "{failure:?}"
    );
    let limit = failure
        .limit()
        .expect("the typed live storage limit is retained");
    assert_eq!(
        limit.setting(),
        fsl_foundation::Setting::I2NativeJoinStorage
    );
    assert_eq!(limit.configured_bound(), bound);
    assert!(limit.actual() > u128::from(bound));
}

#[test]
#[trace("FR-255-AC-66")]
fn small_protocol_input_graph_respects_original_live_storage() {
    with_protocol(|package, _, _, _| {
        let fixture = FixtureContext::new();
        let bounds = fixture.bounds();
        let storage = fixture.storage();
        let bound = storage.bound();
        let graph = run(package, bounds, storage)
            .expect("the original graph is admitted within its storage bound");

        let held = storage
            .reserve(bound - storage.live())
            .expect("reserve the owner's remaining live bytes");
        let failure = run(package, bounds, storage)
            .expect_err("the original graph cannot be constructed while storage is full");
        assert_storage_stop(
            &fsl_package::input_preparation::InputPreparationFailure::Graph(failure),
            bound,
        );
        assert_eq!(storage.live(), bound);
        drop(held);
        assert_eq!(
            run(package, bounds, storage)
                .expect("releasing the lease admits another graph")
                .keys(),
            graph.keys(),
            "admission preserves the genuine graph keys",
        );
    });
}

#[test]
#[trace("FR-255-AC-66", "FR-940-AC-67")]
fn small_protocol_input_graph_preserves_original_cancellation_before_work() {
    with_protocol(|package, _, _, _| {
        let fixture = FixtureContext::new().with_deadline();
        let result = run(package, fixture.bounds(), fixture.storage());
        let failure = result.expect_err("the original cancellation prevents graph preparation");
        let failure = fsl_package::input_preparation::InputPreparationFailure::Graph(failure);
        assert!(
            matches!(
                failure.stop(),
                Some(Stop::Cancelled {
                    cause: CancelCause::Deadline
                })
            ),
            "{failure:?}"
        );
        assert_eq!(fixture.storage().live(), 0);
    });
}

fn complete_input<'p>(
    bare: &'p BarePackage<'p>,
    packages: &ModelPackageInput,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<PackageModelInput<'p>, PendingPackageForm> {
    PackageModelInput::of_item_inputs_cancellable(
        bare,
        None,
        &[],
        packages,
        Default::default(),
        bounds,
        storage,
    )
}

fn assert_input_storage_stop(
    bare: &BarePackage<'_>,
    packages: &ModelPackageInput,
    bounds: &Bounds,
    storage: &StorageBudget,
) {
    let bound = storage.bound();
    let held = storage
        .reserve(bound - storage.live())
        .expect("reserve the owner's remaining live bytes");
    let result = complete_input(bare, packages, bounds, storage);
    let Err(PendingPackageForm::Preparation(failure)) = result else {
        panic!(
            "the original preparation reports its live storage stop: {:?}",
            result.err()
        );
    };
    assert_storage_stop(&failure, bound);
    assert_eq!(storage.live(), bound);
    drop(held);

    let input = complete_input(bare, packages, bounds, storage)
        .expect("the complete original input is admitted after release");
    assert!(input.input().source_package().is_none());
}

#[test]
#[trace("FR-255-AC-66")]
fn small_protocol_complete_input_uses_one_original_storage_owner() {
    with_protocol(|_, bare, packages, _| {
        let fixture = FixtureContext::new();
        assert_input_storage_stop(bare, packages, fixture.bounds(), fixture.storage());
    });
}

struct ProtocolBytes<'a> {
    package: &'a [u8],
    identities: Vec<u8>,
    equality: Vec<u8>,
}

impl<'a> ProtocolBytes<'a> {
    fn of(package: &CheckedPackageV2, supplied: &BarePackage<'_>, bytes: &'a [u8]) -> Self {
        let supply = supplied.supply().expect("original authenticated supply");
        let fixture = FixtureContext::new();
        Self {
            package: bytes,
            identities: supply
                .identities
                .to_bytes(package, fixture.bounds(), fixture.storage())
                .expect("the identity file encodes"),
            equality: supply
                .equality
                .expect("the original equality witness")
                .to_bytes(package, fixture.bounds(), fixture.storage())
                .expect("the equality file encodes"),
        }
    }

    fn with_supply<T>(
        &self,
        packages: &ModelPackageInput,
        limits: V2ReadLimits,
        check: impl FnOnce(&BarePackage<'_>, &Bounds, &StorageBudget) -> T,
    ) -> T {
        let (bounds, storage) = limits.execution_resources(&filament_exact::Cancel::new());
        let evidence = fsl_package::checked_package_evidence(packages, &Default::default())
            .expect("the selected package evidence admits");
        let admitted = fsl_package::admit_checked_package_with_evidence_bounded(
            self.package,
            &evidence,
            limits,
            &bounds,
            &storage,
        )
        .expect("the earlier original strict read is admitted");
        let identities =
            fsl_package::ReadIdentityRows::read(&self.identities, &admitted, &bounds, &storage)
                .expect("the earlier original identity file is admitted");
        let equality =
            fsl_package::ReadEqualityRows::read(&self.equality, &admitted, &bounds, &storage)
                .expect("the original equality file reads");
        let bare = BarePackage::new(&admitted)
            .with_supply(
                fsl_package::BareSupply {
                    identities: &identities,
                    equality: Some(&equality),
                },
                &bounds,
                &storage,
            )
            .expect("the earlier original supply join is admitted");
        check(&bare, &bounds, &storage)
    }
}

#[test]
#[trace("FR-255-AC-15", "FR-255-AC-66")]
fn small_protocol_admission_and_input_keep_the_same_original_storage_owner() {
    with_protocol(|package, supplied, packages, bytes| {
        let bytes = ProtocolBytes::of(package, supplied, bytes);
        bytes.with_supply(
            packages,
            V2ReadLimits::fixture(),
            |bare, bounds, storage| {
                assert_input_storage_stop(bare, packages, bounds, storage);
            },
        );
    });
}
