// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native declaration refutation remains bound to its actual checked request.

#[path = "../../../fsl-package/tests/support/composition_input.rs"]
mod composition_input;
use composition_input::{AdmittedCompositionFixture, CompositionCase};
use fsl_replay_settle::settle::mismatch::interface_mismatch;
use ix_trace_rs::trace;

#[test]
#[trace("FR-289-AC-3", "FR-1051-AC-43", "FSpec-FR-492-AC-13")]
fn source_mismatch_terminal_retains_its_actual_selection_and_first_denial() {
    use filament_exact::{Origin, Role};
    use filament_semantic_value::provenance::OccurrenceKey;
    use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure, OutputAdmissionLimits};
    use fsl_foundation::{BackendId, RequestIndex};
    use fsl_replay_base::proof_result::{transfer_context::TransferOwner, TerminalValue};
    use fsl_replay_settle::settle::mismatch::{
        settle_source_interface_mismatch, MismatchSettlementRefusal,
    };

    for case in [
        CompositionCase::MissingInterface,
        CompositionCase::MissingSupply,
    ] {
        let fixture = AdmittedCompositionFixture::new(case);
        let [composition] = fixture.source.checker_record().compositions() else {
            panic!("one actual checked composition");
        };
        let candidate = interface_mismatch(composition).expect("actual declared mismatch");
        let claim = OccurrenceKey::new(
            composition.node().clone(),
            Origin::new(Role::new("claim"), 0),
        );
        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 8,
            output_bytes: 1_000_000,
        });
        owner.admit_work(7).unwrap();
        let terminal = settle_source_interface_mismatch(
            RequestIndex::new(4),
            BackendId::new("native-composition"),
            &fixture.source,
            &claim,
            &candidate,
            &mut owner,
        )
        .expect("funded declaration-only native refutation");
        assert!(matches!(terminal.value(), TerminalValue::Refuted));
        assert_eq!(owner.work_units(), 8);
        let context = terminal
            .transfer_context()
            .expect("original composition custody");
        assert_eq!(context.claim(), &claim);
        assert_eq!(
            context.kind,
            filament_checked::model::capability::Capability::Composition
        );
        let TransferOwner::Source(graph) = context.owner() else {
            panic!("source owner retained");
        };
        assert!(std::sync::Arc::ptr_eq(
            graph,
            &fixture.source.shared_graph()
        ));

        let mut denied = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 7,
            output_bytes: 1_000_000,
        });
        denied.admit_work(7).unwrap();
        let refusal = settle_source_interface_mismatch(
            RequestIndex::new(4),
            BackendId::new("native-composition"),
            &fixture.source,
            &claim,
            &candidate,
            &mut denied,
        )
        .unwrap_err();
        let MismatchSettlementRefusal::Retention { original, failure } = refusal else {
            panic!("original output owner must refuse retention");
        };
        assert_eq!(original, candidate);
        assert_eq!(
            failure,
            OutputAdmissionFailure::Work {
                limit: 7,
                consumed: 7,
                requested: 1,
            }
        );
        assert_eq!(denied.work_units(), 7);
        assert_eq!(denied.output_bytes(), 0);

        let mut byte_denied = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 8,
            output_bytes: 0,
        });
        byte_denied.admit_work(7).unwrap();
        let refusal = settle_source_interface_mismatch(
            RequestIndex::new(4),
            BackendId::new("native-composition"),
            &fixture.source,
            &claim,
            &candidate,
            &mut byte_denied,
        )
        .unwrap_err();
        let MismatchSettlementRefusal::Retention { original, failure } = refusal else {
            panic!("original output bytes must be admitted before context allocation");
        };
        assert_eq!(original, candidate);
        assert_eq!(
            failure,
            OutputAdmissionFailure::OutputBytes {
                limit: 0,
                consumed: 0,
                requested: owner.output_bytes(),
            }
        );
        assert_eq!(
            (byte_denied.work_units(), byte_denied.output_bytes()),
            (8, 0)
        );

        let declaration = OccurrenceKey::new(
            composition.node().clone(),
            Origin::new(Role::new("declaration"), 0),
        );
        assert!(matches!(
            settle_source_interface_mismatch(
                RequestIndex::new(4),
                BackendId::new("native-composition"),
                &fixture.source,
                &declaration,
                &candidate,
                &mut denied,
            ),
            Err(MismatchSettlementRefusal::Selection)
        ));
        let foreign_occurrence = OccurrenceKey::new(
            composition
                .clauses()
                .first()
                .expect("real selected component clause")
                .reference
                .node
                .clone(),
            Origin::new(Role::new("claim"), 0),
        );
        assert!(matches!(
            settle_source_interface_mismatch(
                RequestIndex::new(4),
                BackendId::new("native-composition"),
                &fixture.source,
                &foreign_occurrence,
                &candidate,
                &mut denied,
            ),
            Err(MismatchSettlementRefusal::Selection)
        ));
        let mut foreign = candidate.clone();
        foreign.premise += 1;
        assert!(matches!(
            settle_source_interface_mismatch(
                RequestIndex::new(4),
                BackendId::new("native-composition"),
                &fixture.source,
                &claim,
                &foreign,
                &mut denied,
            ),
            Err(MismatchSettlementRefusal::Witness)
        ));
        assert_eq!(
            denied.work_units(),
            7,
            "binding refusal precedes new retention work"
        );
    }
}
