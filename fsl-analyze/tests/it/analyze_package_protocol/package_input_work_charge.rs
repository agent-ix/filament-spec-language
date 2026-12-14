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

fn with_protocol(check: impl FnOnce(&CheckedPackageV2)) {
    let documents = crate::litmus::Documents::new();
    let checked = crate::litmus::package(&super::sb_unit(&super::sb_run("", "release", "acquire")));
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
    check(&admitted);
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
    with_protocol(|package| {
        let mut original = NativeJoinBudget::new(u64::MAX, u64::MAX);
        prior(&mut original);
        let (result, work, storage) = run(package, &mut original, &Cancel::new());
        let graph = result.expect("the complete original graph is funded");
        let need = original.consumed();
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
    with_protocol(|package| {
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
