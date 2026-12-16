// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native declaration refutation remains bound to its actual checked request.

#[path = "../../../fsl-package/tests/support/composition_input.rs"]
mod composition_input;
use composition_input::{AdmittedCompositionFixture, CompositionCase};
use fsl_replay_settle::settle::mismatch::interface_mismatch;
use ix_trace_rs::trace;

#[test]
#[trace("FR-289-AC-3", "FR-1030-AC-13", "FR-1051-AC-43")]
fn component_refutation_requires_native_temporal_custody_on_both_routes() {
    use filament_contract_model::{NativeJoinBudget, NativeJoinChargeKind};
    use filament_exact::{Origin, Role};
    use filament_semantic_value::provenance::OccurrenceKey;
    use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure, OutputAdmissionLimits};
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
        Origin::new(Role::new("claim"), 0),
    );
    let snapshots = Default::default();
    let binding = SubjectBinding {
        packages: &fixture.documents,
        snapshots: &snapshots,
        initial: Vec::new(),
        universe_selectors: Vec::new(),
        universes: Vec::new(),
    };
    let output = || {
        OutputAdmission::new(OutputAdmissionLimits {
            work_units: 1_000_000,
            output_bytes: 1_000_000,
        })
    };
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
        Origin::new(Role::new("claim"), 0),
    );
    let (wrong_kind, _) = settle_source_declared_mismatch(
        RequestIndex::new(19),
        BackendId::new("native"),
        &mismatch.source,
        &mismatch_claim,
        &mut output(),
    )
    .expect("genuine native declaration refutation");
    let mut budget = NativeJoinBudget::new(10_000_000, 10_000_000);
    let bare = fixture
        .bare(&mut budget)
        .expect("actual original package handoff");
    let admitted = budget.consumed();
    let mut call_work = None;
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
                &mut output()
            ),
            Err(ComponentRefutationRefusal::Premise)
        ));
        let before = budget.consumed().work;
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
                &mut output()
            ),
            Err(ComponentRefutationRefusal::Premise)
        ));
        let consumed = budget.consumed().work - before;
        if let Some(expected) = call_work {
            assert_eq!(consumed, expected);
        }
        call_work = Some(consumed);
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
            &mut output(),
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
            &mut output(),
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
            &mut output(),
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
            &mut output(),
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
            &mut output(),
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
            &mut output(),
        ),
    ] {
        assert!(matches!(
            refusal,
            Err(ComponentRefutationRefusal::Binding(
                "ordinary component mode"
            ))
        ));
    }
    let bound = admitted.work + call_work.expect("actual native read") - 1;
    let mut exhausted = NativeJoinBudget::new(bound, 10_000_000);
    let bare = fixture
        .bare(&mut exhausted)
        .expect("the original handoff fits before the selected native read");
    assert_eq!(exhausted.consumed().work, admitted.work);
    assert!(exhausted.first_unpaid().is_none());
    let mut owner = output();
    let refused = settle_package_component_refutation(
        RequestIndex::new(0),
        BackendId::new("native"),
        &bare,
        &claim,
        0,
        PremiseDecision::observed(&observed),
        &binding,
        &mut exhausted,
        &mut owner,
    )
    .unwrap_err();
    let ComponentRefutationRefusal::Package(PackageMismatchRefusal::Property(
        fsl_semantics::check::PackagePropertyRefusal::Native {
            denied,
            configured_bound,
            locus,
        },
    )) = refused
    else {
        panic!("the actual last native property visit precedes the premise decision: {refused:?}");
    };
    assert_eq!(denied.kind, NativeJoinChargeKind::Work);
    assert_eq!(denied.amount, 1);
    assert_eq!(configured_bound, bound);
    assert_eq!(Some(denied), exhausted.first_unpaid());
    assert_eq!(locus, exhausted.first_unpaid_locus());
    assert_eq!(owner.work_units(), 0);
    assert_eq!(owner.output_bytes(), 0);
    let before = exhausted.consumed();
    let repeat = settle_package_component_refutation(
        RequestIndex::new(0),
        BackendId::new("native"),
        &bare,
        &claim,
        0,
        PremiseDecision::observed(&observed),
        &binding,
        &mut exhausted,
        &mut owner,
    )
    .unwrap_err();
    let ComponentRefutationRefusal::Package(PackageMismatchRefusal::Native {
        denied: repeated,
        configured_bound: repeated_bound,
        locus: repeated_locus,
    }) = repeat
    else {
        panic!("the latched original refusal is retained");
    };
    assert_eq!(repeated, denied);
    assert_eq!(repeated_bound, configured_bound);
    assert_eq!(repeated_locus, locus);
    assert_eq!(exhausted.consumed(), before);

    let mut owner = OutputAdmission::new(OutputAdmissionLimits {
        work_units: 7,
        output_bytes: 1_000_000,
    });
    owner.admit_work(7).unwrap();
    assert!(matches!(
        settle_source_component_refutation(
            RequestIndex::new(0),
            BackendId::new("native"),
            &fixture.source,
            &claim,
            0,
            PremiseDecision::observed(&observed),
            &binding,
            &mut owner
        ),
        Err(ComponentRefutationRefusal::Output(
            OutputAdmissionFailure::Work {
                limit: 7,
                consumed: 7,
                requested: 1
            }
        ))
    ));
    assert_eq!(owner.work_units(), 7);
    assert_eq!(owner.output_bytes(), 0);
}

#[test]
#[trace("FR-289-AC-3", "FR-1051-AC-43", "FSpec-FR-492-AC-13", "FR-1030-AC-13")]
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

#[test]
#[trace("FR-289-AC-3", "FR-1051-AC-43", "FR-940-AC-64", "FSpec-FR-492-AC-13")]
fn package_mismatch_terminal_preserves_source_parity_and_cumulative_native_owner() {
    use filament_contract_model::NativeJoinBudget;
    use filament_exact::{Origin, Role};
    use filament_semantic_value::provenance::OccurrenceKey;
    use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure, OutputAdmissionLimits};
    use fsl_foundation::{BackendId, RequestIndex};
    use fsl_replay_base::proof_result::transfer_context::TransferOwner;
    use fsl_replay_settle::settle::mismatch::{
        settle_package_interface_mismatch, settle_source_interface_mismatch, MismatchRefusal,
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
            Origin::new(Role::new("claim"), 0),
        );
        let mut budget = NativeJoinBudget::new(10_000_000, 10_000_000);
        let bare = fixture
            .bare(&mut budget)
            .expect("original strict byte handoff");
        let admitted = budget.consumed();
        let mut output = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 32,
            output_bytes: 1_000_000,
        });
        output.admit_work(7).unwrap();
        let terminal = settle_package_interface_mismatch(
            RequestIndex::new(4),
            BackendId::new("package-mismatch"),
            &bare,
            &claim,
            &candidate,
            &mut budget,
            &mut output,
        )
        .expect("native package owner independently derives the same mismatch");
        let checked = budget.consumed();
        assert!(checked.work > admitted.work);
        assert!(checked.storage > admitted.storage);
        assert_eq!(output.work_units(), 8);
        let context = terminal
            .transfer_context()
            .expect("original admitted claim custody");
        assert_eq!(context.claim(), &claim);
        let TransferOwner::Admitted { binding, package } = context.owner() else {
            panic!("retain the actual byte admission, without source fallback");
        };
        assert_eq!(binding, &fixture.admitted.admission_binding());
        assert_eq!(package, fixture.admitted.name());
        let mut source_output = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 32,
            output_bytes: 1_000_000,
        });
        let source = settle_source_interface_mismatch(
            RequestIndex::new(4),
            BackendId::new("source-mismatch"),
            &fixture.source,
            &claim,
            &candidate,
            &mut source_output,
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
        let before_output = (output.work_units(), output.output_bytes());
        assert!(matches!(
            settle_package_interface_mismatch(
                RequestIndex::new(4),
                BackendId::new("package-mismatch"),
                &bare,
                &claim,
                &wrong,
                &mut budget,
                &mut output,
            ),
            Err(MismatchSettlementRefusal::Witness)
        ));
        assert_eq!((output.work_units(), output.output_bytes()), before_output);
        let foreign = OccurrenceKey::new(
            composition
                .clauses()
                .first()
                .unwrap()
                .reference
                .node
                .clone(),
            Origin::new(Role::new("claim"), 0),
        );
        assert!(matches!(
            settle_package_interface_mismatch(
                RequestIndex::new(4),
                BackendId::new("package-mismatch"),
                &bare,
                &foreign,
                &candidate,
                &mut budget,
                &mut output,
            ),
            Err(MismatchSettlementRefusal::Package(
                PackageMismatchRefusal::Selection
            ))
        ));

        let mut stopped_output = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 7,
            output_bytes: 1_000_000,
        });
        stopped_output.admit_work(7).unwrap();
        let refusal = settle_package_interface_mismatch(
            RequestIndex::new(4),
            BackendId::new("package-mismatch"),
            &bare,
            &claim,
            &candidate,
            &mut budget,
            &mut stopped_output,
        )
        .unwrap_err();
        let MismatchSettlementRefusal::Retention { original, failure } = refusal else {
            panic!("first output denial returns the independently computed fact");
        };
        assert_eq!(original, candidate);
        assert_eq!(
            failure,
            OutputAdmissionFailure::Work {
                limit: 7,
                consumed: 7,
                requested: 1
            }
        );
        assert_eq!(
            (stopped_output.work_units(), stopped_output.output_bytes()),
            (7, 0)
        );

        // A separate invocation admits its own real byte handoff and first
        // native item. Its second item uses that SAME original cumulative
        // ledger, one unit below the measured two-item work requirement.
        let call_work = checked.work - admitted.work;
        let bound = admitted.work + 2 * call_work - 1;
        let mut bounded = NativeJoinBudget::new(bound, 10_000_000);
        let bounded_bare = fixture
            .bare(&mut bounded)
            .expect("same original byte admission");
        assert_eq!(bounded.consumed(), admitted);
        let mut bounded_output = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 32,
            output_bytes: 1_000_000,
        });
        settle_package_interface_mismatch(
            RequestIndex::new(4),
            BackendId::new("package-mismatch"),
            &bounded_bare,
            &claim,
            &candidate,
            &mut bounded,
            &mut bounded_output,
        )
        .expect("first native item is genuinely funded");
        let failure = settle_package_interface_mismatch(
            RequestIndex::new(5),
            BackendId::new("package-mismatch"),
            &bounded_bare,
            &claim,
            &candidate,
            &mut bounded,
            &mut bounded_output,
        )
        .unwrap_err();
        let MismatchSettlementRefusal::Package(PackageMismatchRefusal::Mismatch(
            MismatchRefusal::Native {
                denied,
                locus,
                configured_bound,
            },
        )) = failure
        else {
            panic!("second item reaches the existing native kernel before its original work denial: {failure:?}");
        };
        assert_eq!(configured_bound, bound);
        assert_eq!(denied.amount, candidate.component.len() as u128);
        assert_eq!(Some(denied), bounded.first_unpaid());
        assert_eq!(locus, bounded.first_unpaid_locus());
        assert_eq!(locus.unwrap().form, "composition_interface_mismatch");
        let stopped = bounded.consumed();
        let failure = settle_package_interface_mismatch(
            RequestIndex::new(6),
            BackendId::new("package-mismatch"),
            &bounded_bare,
            &claim,
            &candidate,
            &mut bounded,
            &mut bounded_output,
        )
        .unwrap_err();
        let MismatchSettlementRefusal::Package(PackageMismatchRefusal::Native {
            denied: original,
            locus: original_locus,
            configured_bound: original_bound,
        }) = failure
        else {
            panic!("preserve the already latched native denial");
        };
        assert_eq!(
            (original, original_locus, original_bound),
            (denied, locus, bound)
        );
        assert_eq!(bounded.consumed(), stopped);
        assert_eq!(
            bounded_output.work_units(),
            1,
            "neither refused item reaches new output retention"
        );
    }
}

#[test]
#[trace("FR-289-AC-3", "FR-1030-AC-13", "FR-529-AC-13")]
fn both_strict_reader_decisions_remain_observational_after_extraction() {
    use fsl_replay_base::outcome::label::ItemLabel;
    use fsl_replay_settle::settle::entry::{read_analyze_record, read_result_entry, ProviderParty};
    use fsl_replay_settle::settle::premise::{PremiseDecision, TransferPremiseValue};

    let provider = read_result_entry(
        &serde_json::json!({
            "request_index": 4, "backend": "en-1", "kind": "temporal-satisfaction",
            "result": "refuted", "counterexample": 0,
        }),
        0,
        ProviderParty::FirstParty,
    )
    .expect("legitimate first-party stored observation");
    let analyze = read_analyze_record(
        &serde_json::json!({
            "backend": "en-1", "result": "refuted", "cause": null, "settled_by": "result",
        }),
        4,
        "temporal-satisfaction",
        ProviderParty::FirstParty,
        true,
    )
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
