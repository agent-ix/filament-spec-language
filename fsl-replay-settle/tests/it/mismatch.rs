// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native declaration refutation remains bound to its actual checked request.

#[path = "../../../fsl-package/tests/support/composition_input.rs"]
mod composition_input;
use composition_input::{AdmittedCompositionFixture, CompositionCase};
use fsl_replay_base::test_support::prelude::*;
use fsl_replay_settle::settle::mismatch::interface_mismatch;
use ix_trace_rs::trace;

#[test]
#[trace("FR-289-AC-3", "FR-1030-AC-13", "FR-1051-AC-43")]
fn component_refutation_requires_native_temporal_custody_on_both_routes() {
    use filament_contract_model::NativeJoinBudget;
    use filament_exact::{Bounds, Cancel, CancelCause, Stop};
    use filament_semantic_value::provenance::OccurrenceKey;
    use fsl_foundation::{BackendId, RequestIndex};
    use fsl_replay_base::certificate::subject::vocabulary::SubjectBinding;
    use fsl_replay_base::proof_result::TerminalValue;
    use fsl_replay_settle::settle::composition::{
        settle_package_component_refutation, settle_source_component_refutation,
        ComponentRefutationRefusal,
    };
    use fsl_replay_settle::settle::mismatch::{
        settle_source_declared_mismatch, PackageMismatchRefusal,
    };
    use fsl_replay_settle::settle::premise::PremiseDecision;

    let fixture = AdmittedCompositionFixture::new(CompositionCase::Acyclic);
    let [composition] = fixture.source.checker_record().compositions() else {
        panic!("one actual composition");
    };
    let claim = OccurrenceKey::new(
        composition.node().clone(),
        fsl_replay_base::test_support::fixture_origin("claim", 0),
    );
    let snapshots = Default::default();
    let binding = SubjectBinding {
        packages: &fixture.documents,
        snapshots: &snapshots,
        initial: Vec::new(),
        universe_selectors: Vec::new(),
        universes: Vec::new(),
    };
    let execution = FixtureContext::new();
    let (bounds, storage) = (execution.bounds(), execution.storage());
    let observed = fsl_replay_base::proof_result::TerminalRecord::from_value(
        RequestIndex::new(37),
        TerminalValue::Refuted,
    );
    let mismatch = AdmittedCompositionFixture::new(CompositionCase::MissingInterface);
    let [declaration] = mismatch.source.checker_record().compositions() else {
        panic!("one native mismatch");
    };
    let mismatch_claim = OccurrenceKey::new(
        declaration.node().clone(),
        fsl_replay_base::test_support::fixture_origin("claim", 0),
    );
    let (wrong_kind, _) = settle_source_declared_mismatch(
        RequestIndex::new(19),
        BackendId::new("native"),
        &mismatch.source,
        &mismatch_claim,
        bounds,
        storage,
    )
    .expect("genuine native declaration refutation");
    let mut budget = NativeJoinBudget::new(10_000_000, 10_000_000);
    let bare = fixture
        .bare(&mut budget)
        .expect("actual original package handoff");
    for decision in [
        PremiseDecision::observed(&observed),
        PremiseDecision::native(&wrong_kind),
    ] {
        assert!(matches!(
            settle_source_component_refutation(
                RequestIndex::new(0),
                BackendId::new("native"),
                &fixture.source,
                &claim,
                0,
                decision,
                &binding,
                bounds,
                storage,
            ),
            Err(ComponentRefutationRefusal::Premise)
        ));
        assert!(matches!(
            settle_package_component_refutation(
                RequestIndex::new(0),
                BackendId::new("native"),
                &bare,
                &claim,
                0,
                decision,
                &binding,
                &mut budget,
                bounds,
                storage,
            ),
            Err(ComponentRefutationRefusal::Premise)
        ));
    }
    // This temporal result was genuinely issued by its independent model
    // replay, but its owner and clause are not the selected component.
    let foreign = crate::native_refutation_fixture::refuted(RequestIndex::new(41), false);
    {
        let decision = PremiseDecision::native(&foreign);
        let source = settle_source_component_refutation(
            RequestIndex::new(0),
            BackendId::new("native"),
            &fixture.source,
            &claim,
            0,
            decision,
            &binding,
            bounds,
            storage,
        );
        let package = settle_package_component_refutation(
            RequestIndex::new(0),
            BackendId::new("native"),
            &bare,
            &claim,
            0,
            decision,
            &binding,
            &mut budget,
            bounds,
            storage,
        );
        assert!(matches!(
            source,
            Err(ComponentRefutationRefusal::Binding(_))
        ));
        assert!(matches!(
            package,
            Err(ComponentRefutationRefusal::Binding(_))
        ));
    }
    let index = foreign.request_index();
    let copy =
        fsl_replay_base::proof_result::TerminalRecord::from_value(index, foreign.into_value());
    for refusal in [
        settle_source_component_refutation(
            RequestIndex::new(0),
            BackendId::new("native"),
            &fixture.source,
            &claim,
            0,
            PremiseDecision::observed(&copy),
            &binding,
            bounds,
            storage,
        ),
        settle_package_component_refutation(
            RequestIndex::new(0),
            BackendId::new("native"),
            &bare,
            &claim,
            0,
            PremiseDecision::observed(&copy),
            &binding,
            &mut budget,
            bounds,
            storage,
        ),
    ] {
        assert!(matches!(refusal, Err(ComponentRefutationRefusal::Premise)));
    }
    // This is a genuine closure-stutter liveness refutation. It cannot be
    // used by an ordinary component slot, regardless of the property form.
    let closure = crate::native_refutation_fixture::refuted(RequestIndex::new(42), true);
    for refusal in [
        settle_source_component_refutation(
            RequestIndex::new(0),
            BackendId::new("native"),
            &fixture.source,
            &claim,
            0,
            PremiseDecision::native(&closure),
            &binding,
            bounds,
            storage,
        ),
        settle_package_component_refutation(
            RequestIndex::new(0),
            BackendId::new("native"),
            &bare,
            &claim,
            0,
            PremiseDecision::native(&closure),
            &binding,
            &mut budget,
            bounds,
            storage,
        ),
    ] {
        assert!(matches!(
            refusal,
            Err(ComponentRefutationRefusal::Binding(
                "ordinary component mode"
            ))
        ));
    }
    budget.bounds().cancel().cancel(CancelCause::Deadline);
    let retained = storage.live();
    for _ in 0..2 {
        let refused = settle_package_component_refutation(
            RequestIndex::new(0),
            BackendId::new("native"),
            &bare,
            &claim,
            0,
            PremiseDecision::observed(&observed),
            &binding,
            &mut budget,
            bounds,
            storage,
        );
        assert!(matches!(
            refused,
            Err(ComponentRefutationRefusal::Package(
                PackageMismatchRefusal::Stopped(Stop::Cancelled {
                    cause: CancelCause::Deadline
                })
            ))
        ));
        assert_eq!(storage.live(), retained);
    }

    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Requested);
    let stopped = Bounds::new(*bounds.limits(), cancel);
    assert!(matches!(
        settle_source_component_refutation(
            RequestIndex::new(0),
            BackendId::new("native"),
            &fixture.source,
            &claim,
            0,
            PremiseDecision::observed(&observed),
            &binding,
            &stopped,
            storage,
        ),
        Err(ComponentRefutationRefusal::Stopped(Stop::Cancelled {
            cause: CancelCause::Requested
        }))
    ));
    assert_eq!(storage.live(), retained);
}

#[test]
#[trace("FR-289-AC-3", "FR-1051-AC-43", "FSpec-FR-492-AC-13", "FR-1030-AC-13")]
fn source_mismatch_terminal_retains_its_actual_selection_and_first_denial() {
    use filament_exact::{PhysicalStop, Stop, StorageBudget, StorageClass};
    use filament_semantic_value::provenance::OccurrenceKey;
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
            fsl_replay_base::test_support::fixture_origin("claim", 0),
        );
        let execution = FixtureContext::new();
        let (bounds, storage) = (execution.bounds(), execution.storage());
        let before = storage.live();
        let terminal = settle_source_interface_mismatch(
            RequestIndex::new(4),
            BackendId::new("native-composition"),
            &fixture.source,
            &claim,
            &candidate,
            bounds,
            storage,
        )
        .expect("funded declaration-only native refutation");
        assert!(matches!(terminal.value(), TerminalValue::Refuted));
        assert!(
            storage.live() > before,
            "the terminal retains its context lease"
        );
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
        let decision = fsl_replay_settle::settle::premise::PremiseDecision::native(&terminal);
        assert_eq!(decision.request_index(), terminal.request_index());
        assert!(matches!(
            decision.value(),
            fsl_replay_settle::settle::premise::TransferPremiseValue::Other(
                fsl_replay_base::outcome::label::ItemLabel::Refuted
            )
        ));
        assert!(decision.matches_original());
        assert!(std::ptr::eq(
            decision.transfer_context().unwrap(),
            &***context
        ));

        let denied = StorageBudget::new(StorageClass::Workspace, 0);
        let refusal = settle_source_interface_mismatch(
            RequestIndex::new(4),
            BackendId::new("native-composition"),
            &fixture.source,
            &claim,
            &candidate,
            bounds,
            &denied,
        )
        .unwrap_err();
        let MismatchSettlementRefusal::Retention { original, failure } = refusal else {
            panic!("original output owner must refuse retention");
        };
        assert_eq!(original, candidate);
        assert!(matches!(
            failure,
            Stop::Physical(PhysicalStop::WorkspaceLimit { bound: 0, .. })
        ));
        assert_eq!(denied.live(), 0);

        let declaration = OccurrenceKey::new(
            composition.node().clone(),
            fsl_replay_base::test_support::fixture_origin("declaration", 0),
        );
        assert!(matches!(
            settle_source_interface_mismatch(
                RequestIndex::new(4),
                BackendId::new("native-composition"),
                &fixture.source,
                &declaration,
                &candidate,
                bounds,
                &denied,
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
            fsl_replay_base::test_support::fixture_origin("claim", 0),
        );
        assert!(matches!(
            settle_source_interface_mismatch(
                RequestIndex::new(4),
                BackendId::new("native-composition"),
                &fixture.source,
                &foreign_occurrence,
                &candidate,
                bounds,
                &denied,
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
                bounds,
                &denied,
            ),
            Err(MismatchSettlementRefusal::Witness)
        ));
        assert_eq!(denied.live(), 0);
    }
}

#[test]
#[trace("FR-289-AC-3", "FR-1051-AC-43", "FR-940-AC-64", "FSpec-FR-492-AC-13")]
fn package_mismatch_terminal_preserves_source_parity_and_propagates_cancellation() {
    use filament_contract_model::NativeJoinBudget;
    use filament_exact::{CancelCause, Stop};
    use filament_semantic_value::provenance::OccurrenceKey;
    use fsl_foundation::{BackendId, RequestIndex};
    use fsl_replay_base::proof_result::transfer_context::TransferOwner;
    use fsl_replay_settle::settle::mismatch::{
        settle_package_interface_mismatch_bounded, settle_source_interface_mismatch,
        MismatchSettlementRefusal, PackageMismatchRefusal,
    };

    for case in [
        CompositionCase::MissingInterface,
        CompositionCase::MissingSupply,
    ] {
        let fixture = AdmittedCompositionFixture::new(case);
        let [composition] = fixture.source.checker_record().compositions() else {
            panic!("one genuine declaration");
        };
        let candidate = interface_mismatch(composition).expect("genuine declared mismatch");
        let claim = OccurrenceKey::new(
            composition.node().clone(),
            fsl_replay_base::test_support::fixture_origin("claim", 0),
        );
        let mut budget = NativeJoinBudget::new(10_000_000, 10_000_000);
        let bare = fixture
            .bare(&mut budget)
            .expect("original strict byte handoff");
        let (bounds, storage) = (budget.bounds(), budget.storage());
        let before = storage.live();
        let terminal = settle_package_interface_mismatch_bounded(
            RequestIndex::new(4),
            BackendId::new("package-mismatch"),
            &bare,
            &claim,
            &candidate,
            bounds,
            storage,
        )
        .expect("native package owner independently derives the same mismatch");
        assert!(
            storage.live() > before,
            "the terminal retains its context lease"
        );
        let context = terminal
            .transfer_context()
            .expect("original admitted claim custody");
        assert_eq!(context.claim(), &claim);
        let TransferOwner::Admitted { binding, package } = context.owner() else {
            panic!("retain the actual byte admission, without source fallback");
        };
        assert_eq!(binding, &fixture.admitted.admission_binding());
        assert_eq!(package, fixture.admitted.name());
        let source = settle_source_interface_mismatch(
            RequestIndex::new(4),
            BackendId::new("source-mismatch"),
            &fixture.source,
            &claim,
            &candidate,
            bounds,
            storage,
        )
        .expect("genuine native source route");
        assert!(matches!(
            source.value(),
            fsl_replay_base::proof_result::TerminalValue::Refuted
        ));
        assert!(matches!(
            terminal.value(),
            fsl_replay_base::proof_result::TerminalValue::Refuted
        ));
        assert_eq!(source.transfer_context().unwrap().kind, context.kind);

        let mut wrong = candidate.clone();
        wrong.premise += 1;
        let retained = storage.live();
        assert!(matches!(
            settle_package_interface_mismatch_bounded(
                RequestIndex::new(4),
                BackendId::new("package-mismatch"),
                &bare,
                &claim,
                &wrong,
                bounds,
                storage,
            ),
            Err(MismatchSettlementRefusal::Witness)
        ));
        assert_eq!(storage.live(), retained);
        let foreign = OccurrenceKey::new(
            composition
                .clauses()
                .first()
                .unwrap()
                .reference
                .node
                .clone(),
            fsl_replay_base::test_support::fixture_origin("claim", 0),
        );
        assert!(matches!(
            settle_package_interface_mismatch_bounded(
                RequestIndex::new(4),
                BackendId::new("package-mismatch"),
                &bare,
                &foreign,
                &candidate,
                bounds,
                storage,
            ),
            Err(MismatchSettlementRefusal::Package(
                PackageMismatchRefusal::Selection
            ))
        ));

        bounds.cancel().cancel(CancelCause::Requested);
        for index in [5, 6] {
            let refused = settle_package_interface_mismatch_bounded(
                RequestIndex::new(index),
                BackendId::new("package-mismatch"),
                &bare,
                &claim,
                &candidate,
                bounds,
                storage,
            );
            assert!(matches!(
                refused,
                Err(MismatchSettlementRefusal::Package(
                    PackageMismatchRefusal::Stopped(Stop::Cancelled {
                        cause: CancelCause::Requested
                    })
                ))
            ));
            assert_eq!(storage.live(), retained);
        }
    }
}

#[test]
#[trace("FR-289-AC-3", "FR-1030-AC-13", "FR-529-AC-13")]
fn both_strict_reader_decisions_remain_observational_after_extraction() {
    use fsl_replay_base::outcome::label::ItemLabel;
    use fsl_replay_settle::settle::entry::{read_analyze_record, read_result_entry, ProviderParty};
    use fsl_replay_settle::settle::premise::{PremiseDecision, TransferPremiseValue};

    let fixture_context = FixtureContext::new();
    let exec = fsl_foundation::exec::Exec::route_root(
        fixture_context.bounds(),
        fsl_foundation::exec::StorageOwner::new(fixture_context.storage().clone(), "storage.test"),
    );

    let provider = read_result_entry(
        &serde_json::json!({
            "request_index": 4, "backend": "en-1", "kind": "temporal-satisfaction",
            "result": "refuted", "counterexample": 0,
        }),
        0,
        ProviderParty::FirstParty,
        &exec,
    )
    .expect("first-party entry read is not stopped")
    .expect("legitimate first-party stored observation");
    let analyze = read_analyze_record(
        &serde_json::json!({
            "backend": "en-1", "result": "refuted", "cause": null, "settled_by": "result",
        }),
        4,
        "temporal-satisfaction",
        ProviderParty::FirstParty,
        true,
        &exec,
    )
    .expect("analyzer entry read is not stopped")
    .expect("legitimate analyzer stored observation with claimed counterexample bytes");
    for record in [provider.record, analyze.record] {
        let decision = PremiseDecision::observed(&record);
        assert_eq!(decision.request_index().get(), 4);
        assert_eq!(
            decision.value(),
            TransferPremiseValue::Other(ItemLabel::Refuted)
        );
        assert!(decision.transfer_context().is_none());
        assert!(!decision.matches_original());
        let extracted = record.into_value();
        let reparsed = fsl_replay_base::proof_result::TerminalRecord::from_value(
            fsl_foundation::RequestIndex::new(4),
            extracted,
        );
        let decision = PremiseDecision::observed(&reparsed);
        assert_eq!(
            decision.value(),
            TransferPremiseValue::Other(ItemLabel::Refuted)
        );
        assert!(decision.transfer_context().is_none());
        assert!(!decision.matches_original());
    }
}
