// SPDX-License-Identifier: AGPL-3.0-or-later
//! The original native allowance measures one authentic protocol input graph.

use filament_contract_model::{
    CheckedNativeTraversalBudget, CheckedPackage as IrCheckedPackage, CheckedTraversalBudget,
    CheckedTraversalBudgetError, CheckedTraversalCharge, NativeJoinBudget, NativeJoinCharge,
    NativeJoinChargeKind, NativeJoinDeniedCharge, NativeJoinLocus, NativeJoinLocusSource,
};
use filament_exact::{Cancel, CancelCause};
use fsl_eval::simulation::model::{PackageModelInput, PendingPackageForm};
use fsl_package::{BarePackage, V2ReadLimits};
use fsl_package_base::wire_id::{NativeWireGraphError, WireGraph};
use fsl_semantics::model::intake::ModelPackageInput;
use ix_trace_rs::trace;

fn with_protocol(
    check: impl FnOnce(
        &IrCheckedPackage,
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
    package: &IrCheckedPackage,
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
#[trace("FR-255-AC-66")]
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
    with_protocol(|_, bare, packages, _| {
        let mut original = NativeJoinBudget::new(u64::MAX, u64::MAX);
        prior(&mut original);
        let input = complete_input(bare, packages, &mut original)
            .expect("the complete original input is funded");
        assert!(input.input().source_package().is_none());
        let needed = original.consumed();
        let mut exact = NativeJoinBudget::new(needed.work, needed.storage);
        prior(&mut exact);
        complete_input(bare, packages, &mut exact).expect("exact original allowance admits");
        assert_eq!(exact.consumed(), needed);

        let mut short = NativeJoinBudget::new(needed.work - 1, needed.storage);
        prior(&mut short);
        let result = complete_input(bare, packages, &mut short);
        assert_work_denial(result, &short, needed.work, "imported-operation-clauses");
    });
}

fn complete_input<'p>(
    bare: &'p BarePackage<'p>,
    packages: &ModelPackageInput,
    original: &mut NativeJoinBudget,
) -> Result<PackageModelInput<'p>, PendingPackageForm> {
    PackageModelInput::of_item_inputs_cancellable(
        bare,
        None,
        &[],
        packages,
        Default::default(),
        &Cancel::new(),
        original,
    )
}

struct ProtocolBytes<'a> {
    package: &'a [u8],
    identities: Vec<u8>,
    equality: Vec<u8>,
}

impl<'a> ProtocolBytes<'a> {
    fn of(package: &IrCheckedPackage, supplied: &BarePackage<'_>, bytes: &'a [u8]) -> Self {
        let supply = supplied.supply().expect("original authenticated supply");
        Self {
            package: bytes,
            identities: supply
                .identities
                .to_bytes(package)
                .expect("the identity file encodes"),
            equality: supply
                .equality
                .expect("the original equality witness")
                .to_bytes(package)
                .expect("the equality file encodes"),
        }
    }

    fn with_supply<T>(
        &self,
        packages: &ModelPackageInput,
        limits: V2ReadLimits,
        check: impl FnOnce(&BarePackage<'_>, &mut NativeJoinBudget) -> T,
    ) -> T {
        let mut original = limits.native_join_budget();
        let admitted = fsl_package::admit_checked_package_with_budget(
            self.package,
            packages,
            &Default::default(),
            limits,
            &mut original,
        )
        .expect("the earlier original strict read is funded");
        let identities =
            fsl_package::ReadIdentityRows::read(&self.identities, &admitted, &mut original)
                .expect("the earlier original identity file is funded");
        let equality = fsl_package::ReadEqualityRows::read(&self.equality, &admitted)
            .expect("the original equality file reads");
        let bare = BarePackage::new(&admitted)
            .with_supply(
                fsl_package::BareSupply {
                    identities: &identities,
                    equality: Some(&equality),
                },
                &mut original,
            )
            .expect("the earlier original supply join is funded");
        check(&bare, &mut original)
    }
}

fn assert_work_denial(
    result: Result<PackageModelInput<'_>, PendingPackageForm>,
    original: &NativeJoinBudget,
    needed: u64,
    form: &str,
) -> Boundary {
    use fsl_package::input_preparation::InputPreparationStop;

    let Err(PendingPackageForm::Preparation(failure)) = result else {
        panic!(
            "the original preparation stop is retained: {:?}",
            result.err()
        );
    };
    let Some(InputPreparationStop::Native(CheckedTraversalBudgetError::Exhausted {
        denied,
        bound,
        paid,
        locus,
    })) = failure.stop()
    else {
        panic!("the first unpaid preparation charge is retained: {failure:?}");
    };
    assert_eq!(bound, needed - 1);
    assert_eq!(denied.kind, NativeJoinChargeKind::Work);
    assert_eq!(paid, original.consumed());
    assert_eq!(original.first_unpaid(), Some(denied));
    assert_eq!(original.first_unpaid_locus(), Some(locus));
    let limit = failure.limit().expect("the typed work limit");
    assert_eq!(limit.setting(), fsl_foundation::Setting::I2WorkUnits);
    assert_eq!(limit.configured_bound(), bound);
    assert_eq!(limit.actual(), u128::from(needed));
    assert_eq!(u128::from(paid.work) + denied.amount, limit.actual());
    assert_eq!(locus.source, NativeJoinLocusSource::Package);
    assert_eq!(locus.form, form, "{failure:?}");
    (paid, denied, locus)
}

#[test]
#[trace("FR-255-AC-15", "FR-255-AC-66")]
fn small_protocol_admission_and_input_keep_the_same_original_native_allowance() {
    with_protocol(|package, supplied, packages, bytes| {
        let bytes = ProtocolBytes::of(package, supplied, bytes);
        let limits = V2ReadLimits::fixture();
        assert_eq!(limits.work, 16_777_216);
        let funded = |bare: &BarePackage<'_>, original: &mut NativeJoinBudget| {
            let joined = original.consumed();
            assert!(joined.work > 0 && joined.storage > 0);
            let input = complete_input(bare, packages, original)
                .expect("the complete original input is funded on the same ledger");
            assert!(input.input().source_package().is_none());
            let complete = original.consumed();
            assert!(complete.work > joined.work && complete.storage > joined.storage);
            complete
        };
        let needed = bytes.with_supply(packages, limits, funded);
        let exact = limits.with_work(needed.work).with_storage(needed.storage);
        assert_eq!(bytes.with_supply(packages, exact, funded), needed);
    });
}

#[test]
#[trace("FR-255-AC-66")]
fn small_protocol_one_short_original_chain_names_each_actual_work_bound() {
    with_protocol(|package, supplied, packages, bytes| {
        let bytes = ProtocolBytes::of(package, supplied, bytes);
        let limits = V2ReadLimits::fixture();
        let graph = |bare: &BarePackage<'_>, original: &mut NativeJoinBudget| {
            let (result, last_work, _) = run(bare.package(), original, &Cancel::new());
            result.expect("the genuine graph is funded on its original allowance");
            (
                original.consumed(),
                last_work.expect("the genuine graph charges work"),
            )
        };
        let (graph_need, graph_last) = bytes.with_supply(packages, limits, graph);
        let graph_exact = limits
            .with_work(graph_need.work)
            .with_storage(graph_need.storage);
        assert_eq!(
            bytes.with_supply(packages, graph_exact, graph),
            (graph_need, graph_last)
        );

        let complete = bytes.with_supply(packages, limits, |bare, original| {
            complete_input(bare, packages, original).expect("the native input is funded");
            original.consumed()
        });
        for (need, form) in [
            (graph_need.work, "model-input-graph"),
            (complete.work, "imported-operation-clauses"),
        ] {
            let short = limits.with_work(need - 1).with_storage(complete.storage);
            bytes.with_supply(packages, short, |bare, original| {
                let joined = original.consumed();
                let result = complete_input(bare, packages, original);
                let boundary = assert_work_denial(result, original, need, form);
                assert!(boundary.0.work >= joined.work && boundary.0.storage >= joined.storage);
                if form == "model-input-graph" {
                    assert_eq!(boundary, graph_last);
                }
            });
        }
    });
}
