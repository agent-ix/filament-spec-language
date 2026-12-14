// SPDX-License-Identifier: AGPL-3.0-or-later
//! The original native allowance measures one authentic protocol input graph.

use filament_contract_model::{
    CheckedNativeTraversalBudget, CheckedPackageV2, CheckedTraversalBudget,
    CheckedTraversalBudgetError, CheckedTraversalCharge, NativeJoinBudget, NativeJoinCharge,
    NativeJoinChargeKind, NativeJoinDeniedCharge, NativeJoinLocus, NativeJoinLocusSource,
};
use filament_exact::{Cancel, CancelCause};
use fsl_package_base::wire_id::{NativeWireGraphError, WireGraph};
use ix_trace_rs::trace;

fn with_protocol(
    check: impl FnOnce(
        &CheckedPackageV2,
        &fsl_package::BarePackage<'_>,
        &fsl_semantics::model::intake::ModelPackageInput,
        &[u8],
    ),
) {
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
    .expect("the original bytes strictly admit before the measured operation");
    let mut supply_budget = fsl_package::V2ReadLimits::fixture().native_join_budget();
    let identities = fsl_package::identity_rows(&emission, &admitted, &mut supply_budget)
        .expect("original identity rows");
    let equality = fsl_package::equality_witness(&emission, &admitted, &mut supply_budget)
        .expect("original equality witness");
    let bare = fsl_package::BarePackage::new(&admitted)
        .with_supply(
            fsl_package::BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut supply_budget,
        )
        .expect("the original supply admits before input preparation");
    check(
        &admitted,
        &bare,
        &documents.packages,
        emission.package().bytes(),
    );
}

type Boundary = (NativeJoinCharge, NativeJoinDeniedCharge, NativeJoinLocus);

struct Recording<'a> {
    original: CheckedNativeTraversalBudget<'a>,
    last_work: Option<Boundary>,
    last_storage: Option<Boundary>,
}

impl CheckedTraversalBudget for Recording<'_> {
    type Error = CheckedTraversalBudgetError;

    fn charge(&mut self, event: CheckedTraversalCharge) -> Result<(), Self::Error> {
        let before = self.original.consumed();
        self.original.charge(event)?;
        let (kind, amount, locus) = match event {
            CheckedTraversalCharge::Work { units, locus } => {
                (NativeJoinChargeKind::Work, units, locus)
            }
            CheckedTraversalCharge::Storage { footprint, locus } => (
                NativeJoinChargeKind::Storage,
                footprint.logical_units,
                locus,
            ),
            CheckedTraversalCharge::AllocationReservation { .. } => return Ok(()),
        };
        if amount != 0 {
            let boundary = Some((before, NativeJoinDeniedCharge { kind, amount }, locus));
            match kind {
                NativeJoinChargeKind::Work => self.last_work = boundary,
                NativeJoinChargeKind::Storage => self.last_storage = boundary,
            }
        }
        Ok(())
    }
}

fn prior(original: &mut NativeJoinBudget) {
    original
        .accounted_charge(
            NativeJoinChargeKind::Work,
            7,
            NativeJoinLocus {
                source: NativeJoinLocusSource::Package,
                form: "protocol-input-prefix",
            },
        )
        .expect("the original prior sibling is funded");
}

fn run(
    package: &CheckedPackageV2,
    original: &mut NativeJoinBudget,
    cancel: &Cancel,
) -> (
    Result<WireGraph, NativeWireGraphError<CheckedTraversalBudgetError>>,
    Option<Boundary>,
    Option<Boundary>,
) {
    let mut recording = Recording {
        original: CheckedNativeTraversalBudget::new(original, cancel),
        last_work: None,
        last_storage: None,
    };
    let graph = package.resolved_graph();
    let result = WireGraph::try_with_operand_rows_native(
        graph.nodes.iter().map(|node| &node.node_id),
        &graph.operand_rows,
        &mut recording,
    );
    (result, recording.last_work, recording.last_storage)
}

#[test]
#[trace("FR-255-AC-18", "FR-255-AC-19", "FR-255-AC-66")]
fn small_protocol_input_graph_keeps_its_exact_original_native_charge() {
    with_protocol(|package, _, _, _| {
        let mut original = NativeJoinBudget::new(u64::MAX, u64::MAX);
        prior(&mut original);
        let (result, work, storage) = run(package, &mut original, &Cancel::new());
        let graph = result.expect("the complete original graph is funded");
        let need = original.consumed();
        assert_eq!(
            need,
            NativeJoinCharge {
                work: 353_352,
                storage: 45_110
            }
        );
        eprintln!(
            "small protocol input graph: nodes={}, work={}, storage={}, prior_work=7",
            graph.keys().len(),
            need.work,
            need.storage
        );
        let mut exact = NativeJoinBudget::new(need.work, need.storage);
        prior(&mut exact);
        let (result, _, _) = run(package, &mut exact, &Cancel::new());
        assert_eq!(result.unwrap().keys(), graph.keys());
        assert_eq!(exact.consumed(), need);
        for (kind, expected) in [
            (NativeJoinChargeKind::Work, work.unwrap()),
            (NativeJoinChargeKind::Storage, storage.unwrap()),
        ] {
            let (work, storage) = match kind {
                NativeJoinChargeKind::Work => (need.work - 1, need.storage),
                NativeJoinChargeKind::Storage => (need.work, need.storage - 1),
            };
            let mut short = NativeJoinBudget::new(work, storage);
            prior(&mut short);
            let (result, _, _) = run(package, &mut short, &Cancel::new());
            let Err(NativeWireGraphError::Funding(CheckedTraversalBudgetError::Exhausted {
                denied,
                bound,
                paid,
                locus,
            })) = result
            else {
                panic!("the original first unpaid event is retained: {result:?}");
            };
            assert_eq!((paid, denied, locus), expected);
            assert_eq!(short.consumed(), paid);
            assert_eq!(
                bound,
                match kind {
                    NativeJoinChargeKind::Work => work,
                    NativeJoinChargeKind::Storage => storage,
                }
            );
            let failure = fsl_package::input_preparation::InputPreparationFailure::Stop(
                fsl_package::input_preparation::InputPreparationStop::Native(
                    CheckedTraversalBudgetError::Exhausted {
                        denied,
                        bound,
                        paid,
                        locus,
                    },
                ),
            );
            assert_eq!(
                failure.limit().unwrap().setting(),
                match kind {
                    NativeJoinChargeKind::Work => fsl_foundation::Setting::I2WorkUnits,
                    NativeJoinChargeKind::Storage => fsl_foundation::Setting::I2NativeJoinStorage,
                }
            );
        }
    });
}

#[test]
#[trace("FR-255-AC-66", "FR-940-AC-67")]
fn small_protocol_input_graph_preserves_original_cancellation_before_work() {
    with_protocol(|package, _, _, _| {
        let cancel = Cancel::new();
        let mut original = NativeJoinBudget::new(u64::MAX, u64::MAX);
        prior(&mut original);
        cancel.cancel(CancelCause::Deadline);
        let (result, _, _) = run(package, &mut original, &cancel);
        assert!(
            matches!(result, Err(NativeWireGraphError::Funding(
            CheckedTraversalBudgetError::Cancelled { cause: CancelCause::Deadline, paid, .. }
        )) if paid == original.consumed()),
            "{result:?}"
        );
        assert_eq!(
            original.consumed(),
            NativeJoinCharge {
                work: 7,
                storage: 0
            }
        );
    });
}

#[test]
#[trace("FR-255-AC-66")]
fn small_protocol_complete_input_uses_one_original_native_allowance() {
    with_protocol(|package, bare, packages, _| {
        let mut original = NativeJoinBudget::new(u64::MAX, u64::MAX);
        prior(&mut original);
        let input = fsl_eval::simulation::model::PackageModelInput::of_item_inputs_cancellable(
            bare,
            None,
            &[],
            packages,
            Default::default(),
            &Cancel::new(),
            &mut original,
        )
        .expect("the complete original input is funded");
        assert!(input.input().source_package().is_none());
        let need = original.consumed();
        eprintln!(
            "small protocol complete input: nodes={}, work={}, storage={}, prior_work=7",
            package.resolved_graph().nodes.len(),
            need.work,
            need.storage
        );
    });
}

#[test]
#[trace("FR-255-AC-15", "FR-255-AC-66")]
fn small_protocol_admission_and_input_keep_the_same_original_native_allowance() {
    with_protocol(|package, supplied, packages, bytes| {
        let supply = supplied.supply().expect("original authenticated supply");
        let identity_bytes = supply.identities.to_bytes(package).unwrap();
        let equality_bytes = supply.equality.unwrap().to_bytes(package).unwrap();
        let limits = fsl_package::V2ReadLimits::fixture();
        assert_eq!(limits.work, 16_777_216);
        let mut original = limits.native_join_budget();
        let admitted = fsl_package::admit_checked_package_with_budget(
            bytes,
            packages,
            &Default::default(),
            limits,
            &mut original,
        )
        .expect("the original strict read is funded");
        let read = original.consumed();
        let identities =
            fsl_package::ReadIdentityRows::read(&identity_bytes, &admitted, &mut original)
                .expect("the original identity file is funded");
        let files = original.consumed();
        let equality = fsl_package::ReadEqualityRows::read(&equality_bytes, &admitted).unwrap();
        let bare = fsl_package::BarePackage::new(&admitted)
            .with_supply(
                fsl_package::BareSupply {
                    identities: &identities,
                    equality: Some(&equality),
                },
                &mut original,
            )
            .expect("the original supply join is funded");
        let joined = original.consumed();
        eprintln!(
            "small protocol native prefix: strict={}, identity_file={}, joined={}, storage={}, prior_work=0",
            read.work, files.work, joined.work, joined.storage
        );
        let input = fsl_eval::simulation::model::PackageModelInput::of_item_inputs_cancellable(
            &bare,
            None,
            &[],
            packages,
            Default::default(),
            &Cancel::new(),
            &mut original,
        )
        .expect("the complete original input is funded on the same ledger");
        assert!(input.input().source_package().is_none());
        let complete = original.consumed();
        assert_eq!(
            complete,
            NativeJoinCharge {
                work: 1_169_876,
                storage: 234_682
            }
        );
        assert!(
            read.work <= files.work && files.work <= joined.work && joined.work <= complete.work
        );
        eprintln!("small protocol cumulative native work: strict={}, identity_file={}, joined={}, complete={}, storage={}, prior_work=0", read.work, files.work, joined.work, complete.work, complete.storage);
    });
}

#[test]
#[trace("FR-255-AC-18", "FR-255-AC-19", "FR-255-AC-66")]
fn small_protocol_one_short_original_chain_names_each_actual_work_bound() {
    for (need, form) in [
        (1_169_876, "timed-model-input"),
        (794_474 + 353_345, "model-input-graph"),
    ] {
        with_protocol(|package, supplied, packages, bytes| {
            let supply = supplied.supply().unwrap();
            let identity_bytes = supply.identities.to_bytes(package).unwrap();
            let equality_bytes = supply.equality.unwrap().to_bytes(package).unwrap();
            let limits = fsl_package::V2ReadLimits::fixture().with_work(need - 1);
            let mut original = limits.native_join_budget();
            let admitted = fsl_package::admit_checked_package_with_budget(
                bytes,
                packages,
                &Default::default(),
                limits,
                &mut original,
            )
            .expect("the earlier original strict read is funded");
            let identities =
                fsl_package::ReadIdentityRows::read(&identity_bytes, &admitted, &mut original)
                    .expect("the earlier original identity file is funded");
            let equality = fsl_package::ReadEqualityRows::read(&equality_bytes, &admitted).unwrap();
            let bare = fsl_package::BarePackage::new(&admitted)
                .with_supply(
                    fsl_package::BareSupply {
                        identities: &identities,
                        equality: Some(&equality),
                    },
                    &mut original,
                )
                .expect("the earlier original supply join is funded");
            let result = fsl_eval::simulation::model::PackageModelInput::of_item_inputs_cancellable(
                &bare,
                None,
                &[],
                packages,
                Default::default(),
                &Cancel::new(),
                &mut original,
            );
            let Err(fsl_eval::simulation::model::PendingPackageForm::Preparation(failure)) = result
            else {
                panic!(
                    "the original preparation stop is retained: {:?}",
                    result.err()
                );
            };
            let Some(fsl_package::input_preparation::InputPreparationStop::Native(
                CheckedTraversalBudgetError::Exhausted {
                    denied,
                    bound,
                    paid,
                    locus,
                },
            )) = failure.stop()
            else {
                panic!("{failure:?}")
            };
            assert_eq!(bound, need - 1);
            assert_eq!(denied.kind, NativeJoinChargeKind::Work);
            assert_eq!(denied.amount, 1);
            assert_eq!(paid.work, need - 1);
            assert_eq!(paid, original.consumed());
            assert_eq!(original.first_unpaid(), Some(denied));
            assert_eq!(
                failure.limit().unwrap().setting(),
                fsl_foundation::Setting::I2WorkUnits
            );
            assert!(u128::from(paid.work) + denied.amount > u128::from(bound));
            assert_eq!(locus.form, form, "{failure:?}");
        });
    }
}
