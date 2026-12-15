// SPDX-License-Identifier: AGPL-3.0-or-later
#[cfg(test)]
mod mismatch_budget_tests {
    use super::super::admitted_fixture::{AdmittedCompositionFixture, CompositionCase};
    use super::super::tests::{constraint, node_in};
    use super::*;
    use ix_trace_rs::trace;

    fn ledger(work: u64, storage: u64) -> NativeJoinBudget {
        let mut budget = NativeJoinBudget::new(work, storage);
        budget.resume();
        budget
    }

    fn peer(name: &str) -> ClauseRef {
        ClauseRef {
            component: "Producer".into(),
            name: name.into(),
            node: node_in("producer", name),
        }
    }

    fn needed(
        context: &NodeKey,
        kind: FairnessKind,
        granularity: FairnessGranularity,
    ) -> ClauseConstraint {
        ClauseConstraint {
            context: context.clone(),
            operation: Identifier::new("inc").unwrap(),
            constraint: constraint(kind, granularity),
        }
    }

    fn witness(
        peer: &ClauseRef,
        premise: usize,
        reason: MismatchReason,
    ) -> Option<InterfaceMismatch> {
        Some(InterfaceMismatch {
            component: peer.component.clone(),
            interface: peer.node.clone(),
            premise,
            reason,
        })
    }

    /// Trace: FR-1044-AC-14
    #[test]
    fn mismatch_reason_major_oracle_prefers_later_absent_to_earlier_weaker() {
        let fenced = peer("Fenced");
        let pings = peer("Pings");
        let context = node_in("producer", "Counter");
        let required = [needed(
            &context,
            FairnessKind::Strong,
            FairnessGranularity::Each,
        )];
        let needs = [
            MismatchNeed {
                premise: 3,
                peer: &fenced,
            },
            MismatchNeed {
                premise: 4,
                peer: &pings,
            },
        ];
        let clauses = [
            MismatchClauseFairness {
                peer: &fenced,
                needed: &required,
            },
            MismatchClauseFairness {
                peer: &pings,
                needed: &[],
            },
        ];
        let declared = [&fenced];
        let facts = MismatchFacts {
            needs: &needs,
            declared: &declared,
            clauses: &clauses,
            supplies: &[],
        };
        assert_eq!(
            interface_mismatch_over(facts, &mut ledger(10_000, 10_000)).unwrap(),
            witness(&pings, 4, MismatchReason::Absent)
        );
        assert_eq!(
            interface_mismatch_over(
                MismatchFacts {
                    declared: &[],
                    ..facts
                },
                &mut ledger(10_000, 10_000)
            )
            .unwrap(),
            witness(&fenced, 3, MismatchReason::Absent)
        );
        let both = [&fenced, &pings];
        assert_eq!(
            interface_mismatch_over(
                MismatchFacts {
                    declared: &both,
                    ..facts
                },
                &mut ledger(10_000, 10_000)
            )
            .unwrap(),
            witness(&fenced, 3, MismatchReason::Weaker)
        );
        // Equal full peer identities still report their first original slot.
        let repeated = [
            MismatchNeed {
                premise: 3,
                peer: &fenced,
            },
            MismatchNeed {
                premise: 4,
                peer: &fenced,
            },
        ];
        assert_eq!(
            interface_mismatch_over(
                MismatchFacts {
                    needs: &repeated,
                    ..facts
                },
                &mut ledger(10_000, 10_000)
            )
            .unwrap(),
            witness(&fenced, 3, MismatchReason::Weaker)
        );
    }

    /// Trace: FR-1044-AC-14
    #[test]
    fn mismatch_compares_complete_clause_and_original_operation_identities() {
        let original = peer("Shared");
        let needs = [MismatchNeed {
            premise: 7,
            peer: &original,
        }];
        let mut component = original.clone();
        component.component = "Other".into();
        let mut name = original.clone();
        name.name = "Different".into();
        let mut owner = original.clone();
        owner.node = node_in("other-owner", "Shared");
        for changed in [component, name, owner] {
            let declared = [&changed];
            let facts = MismatchFacts {
                needs: &needs,
                declared: &declared,
                clauses: &[],
                supplies: &[],
            };
            assert_eq!(
                interface_mismatch_over(facts, &mut ledger(10_000, 10_000)).unwrap(),
                witness(&original, 7, MismatchReason::Absent)
            );
        }
        let context = node_in("producer", "Counter");
        let foreign = node_in("other-owner", "Counter");
        let operation = Identifier::new("inc").unwrap();
        let other_operation = Identifier::new("other").unwrap();
        let required = [needed(
            &context,
            FairnessKind::Weak,
            FairnessGranularity::Whole,
        )];
        let clauses = [MismatchClauseFairness {
            peer: &original,
            needed: &required,
        }];
        let declared = [&original];
        for (context, operation) in [(&foreign, &operation), (&context, &other_operation)] {
            let supplies = [MismatchSupply {
                context,
                operation,
                kind: FairnessKind::Strong,
                granularity: FairnessGranularity::Each,
            }];
            let facts = MismatchFacts {
                needs: &needs,
                declared: &declared,
                clauses: &clauses,
                supplies: &supplies,
            };
            assert_eq!(
                interface_mismatch_over(facts, &mut ledger(10_000, 10_000)).unwrap(),
                witness(&original, 7, MismatchReason::Weaker)
            );
        }
    }

    /// Trace: FR-1044-AC-14, FSpec-FR-176-AC-12, FSpec-FR-492-AC-27
    #[test]
    #[trace("FSpec-FR-362-AC-9")]
    fn mismatch_strength_matrix_matches_the_existing_fairness_law() {
        let peer = peer("Sends");
        let context = node_in("producer", "Counter");
        let operation = Identifier::new("inc").unwrap();
        let needs = [MismatchNeed {
            premise: 3,
            peer: &peer,
        }];
        let declared = [&peer];
        let strengths = [
            (FairnessKind::Weak, FairnessGranularity::Whole),
            (FairnessKind::Weak, FairnessGranularity::Each),
            (FairnessKind::Strong, FairnessGranularity::Whole),
            (FairnessKind::Strong, FairnessGranularity::Each),
        ];
        // Rows are supplies, columns needs. This frozen oracle is not computed
        // by strength_implies or by the new decision core.
        let implies = [
            [true, false, false, false],
            [false, true, false, false],
            [true, false, true, false],
            [true, true, true, true],
        ];
        for (row, &(kind, granularity)) in strengths.iter().enumerate() {
            let supplies = [MismatchSupply {
                context: &context,
                operation: &operation,
                kind,
                granularity,
            }];
            for (column, &(kind, granularity)) in strengths.iter().enumerate() {
                let required = [needed(&context, kind, granularity)];
                let clauses = [MismatchClauseFairness {
                    peer: &peer,
                    needed: &required,
                }];
                let facts = MismatchFacts {
                    needs: &needs,
                    declared: &declared,
                    clauses: &clauses,
                    supplies: &supplies,
                };
                let expected = if implies[row][column] {
                    None
                } else {
                    witness(&peer, 3, MismatchReason::Weaker)
                };
                assert_eq!(
                    interface_mismatch_over(facts, &mut ledger(10_000, 10_000)).unwrap(),
                    expected,
                    "supply row {row}, need column {column}"
                );
            }
        }
    }

    /// Trace: FR-1044-AC-14
    #[test]
    fn mismatch_keeps_empty_and_legacy_missing_clause_facts_vacuously_met() {
        let peer = peer("Sends");
        let needs = [MismatchNeed {
            premise: 3,
            peer: &peer,
        }];
        let declared = [&peer];
        let empty = [MismatchClauseFairness {
            peer: &peer,
            needed: &[],
        }];
        for clauses in [&[][..], &empty[..]] {
            let facts = MismatchFacts {
                needs: &needs,
                declared: &declared,
                clauses,
                supplies: &[],
            };
            let mut budget = ledger(10_000, 0);
            assert_eq!(interface_mismatch_over(facts, &mut budget).unwrap(), None);
            assert_eq!(
                budget.consumed().storage,
                0,
                "no owned output means no output allocation charge"
            );
        }
        let facts = MismatchFacts {
            needs: &[],
            declared: &[],
            clauses: &[],
            supplies: &[],
        };
        let mut prior = ledger(11, 5);
        let locus = NativeJoinLocus {
            source: NativeJoinLocusSource::ReachedRow(37),
            form: "caller_selection",
        };
        let original = prior
            .accounted_charge(NativeJoinChargeKind::Storage, 6, locus)
            .unwrap_err();
        let before = prior.consumed();
        assert!(matches!(interface_mismatch_over(facts, &mut prior),
            Err(MismatchRefusal::Native { denied, locus: Some(actual), configured_bound: 5 })
                if denied == original && actual == locus));
        assert_eq!(prior.consumed(), before);
    }

    /// Trace: FR-1044-AC-14
    #[test]
    fn mismatch_exact_short_and_zero_budgets_preserve_original_native_metadata() {
        let mut peer = peer("Sends");
        peer.component = "Produçer".into();
        let context = node_in("producer", "Counter");
        let operation = Identifier::new("inc").unwrap();
        let required = [needed(
            &context,
            FairnessKind::Strong,
            FairnessGranularity::Each,
        )];
        let clauses = [MismatchClauseFairness {
            peer: &peer,
            needed: &required,
        }];
        let supplies = [MismatchSupply {
            context: &context,
            operation: &operation,
            kind: FairnessKind::Weak,
            granularity: FairnessGranularity::Whole,
        }];
        let needs = [MismatchNeed {
            premise: 3,
            peer: &peer,
        }];
        let declared = [&peer];
        let facts = MismatchFacts {
            needs: &needs,
            declared: &declared,
            clauses: &clauses,
            supplies: &supplies,
        };
        let mut measured = ledger(10_000, 10_000);
        let expected = witness(&peer, 3, MismatchReason::Weaker);
        assert_eq!(
            interface_mismatch_over(facts, &mut measured).unwrap(),
            expected
        );
        let paid = measured.consumed();
        assert_eq!(
            paid.storage,
            2 + u64::try_from(peer.component.len()).unwrap()
        );
        let mut exact = ledger(paid.work, paid.storage);
        assert_eq!(
            interface_mismatch_over(facts, &mut exact).unwrap(),
            expected
        );
        assert_eq!(exact.consumed(), paid);
        for kind in [NativeJoinChargeKind::Work, NativeJoinChargeKind::Storage] {
            for bound in [
                0,
                match kind {
                    NativeJoinChargeKind::Work => paid.work - 1,
                    NativeJoinChargeKind::Storage => paid.storage - 1,
                },
            ] {
                let mut short = ledger(
                    if kind == NativeJoinChargeKind::Work {
                        bound
                    } else {
                        paid.work
                    },
                    if kind == NativeJoinChargeKind::Storage {
                        bound
                    } else {
                        paid.storage
                    },
                );
                let refusal = interface_mismatch_over(facts, &mut short).unwrap_err();
                let MismatchRefusal::Native {
                    denied,
                    locus,
                    configured_bound,
                } = refusal
                else {
                    panic!("the caller's original native ledger denies before copying");
                };
                assert_eq!(denied.kind, kind);
                assert_eq!(Some(denied), short.first_unpaid());
                assert_eq!(locus, short.first_unpaid_locus());
                assert_eq!(configured_bound, bound);
                assert_eq!(locus.unwrap().form, "composition_interface_mismatch");
                assert!(denied.amount > 0);
                if kind == NativeJoinChargeKind::Work && bound == 0 {
                    assert_eq!(denied.amount, 1);
                    assert_eq!(short.consumed().storage, 0);
                }
            }
        }
        let mut reused = ledger(paid.work * 2, paid.storage * 2 - 1);
        interface_mismatch_over(facts, &mut reused).unwrap();
        assert!(matches!(
            interface_mismatch_over(facts, &mut reused),
            Err(MismatchRefusal::Native {
                denied: NativeJoinDeniedCharge {
                    kind: NativeJoinChargeKind::Storage,
                    ..
                },
                ..
            })
        ));
    }

    /// Trace: FR-530-AC-1, FR-1044-AC-14
    #[test]
    fn mismatch_source_wrapper_and_bounded_facts_preserve_genuine_supplied_interfaces() {
        let fixture = AdmittedCompositionFixture::new(CompositionCase::Acyclic);
        let [composition] = fixture.source.checker_record().compositions() else {
            panic!("one real checked source composition");
        };
        let slots = composition.slots();
        let needs: Vec<_> = slots
            .iter()
            .filter(|slot| matches!(slot.role, SlotRole::Rely | SlotRole::LivenessDependency))
            .map(|slot| MismatchNeed {
                premise: slot.index,
                peer: slot.on.as_ref().unwrap(),
            })
            .collect();
        assert_eq!(
            needs.iter().map(|need| need.premise).collect::<Vec<_>>(),
            [4, 5]
        );
        assert_eq!(
            needs
                .iter()
                .map(|need| need.peer.to_string())
                .collect::<Vec<_>>(),
            ["Producer::Shared", "Producer::Sends"]
        );
        let declared: Vec<_> = composition
            .guarantees()
            .iter()
            .map(|row| &row.reference)
            .collect();
        let clauses: Vec<_> = composition
            .clauses()
            .iter()
            .map(|row| MismatchClauseFairness {
                peer: &row.reference,
                needed: &row.fairness,
            })
            .collect();
        let supplies: Vec<_> = composition
            .supplies()
            .iter()
            .map(|row| MismatchSupply {
                context: &row.context,
                operation: &row.operation,
                kind: row.kind,
                granularity: row.granularity,
            })
            .collect();
        let sends = clauses.iter().find(|row| row.peer.name == "Sends").unwrap();
        assert_eq!(sends.needed.len(), 1);
        assert_eq!(supplies.len(), 1);
        assert_eq!(sends.needed[0].context, *supplies[0].context);
        assert_eq!(sends.needed[0].operation, *supplies[0].operation);
        assert_eq!(
            (
                sends.needed[0].constraint.kind(),
                sends.needed[0].constraint.granularity()
            ),
            (FairnessKind::Weak, FairnessGranularity::Each)
        );
        assert_eq!(
            (supplies[0].kind, supplies[0].granularity),
            (FairnessKind::Weak, FairnessGranularity::Each)
        );
        // Both interfaces are declared; Shared has no fairness, and the actual
        // Sends weak/each operation is supplied. None is an independent oracle.
        assert_eq!(interface_mismatch(composition), None);
        let facts = MismatchFacts {
            needs: &needs,
            declared: &declared,
            clauses: &clauses,
            supplies: &supplies,
        };
        assert_eq!(
            interface_mismatch_over(facts, &mut ledger(10_000, 10_000)).unwrap(),
            None
        );
    }

    #[test]
    #[trace("FR-289-AC-3", "FR-1051-AC-43", "FSpec-FR-492-AC-13")]
    fn source_mismatch_terminal_retains_its_actual_selection_and_first_denial() {
        use filament_exact::{Origin, Role};
        use filament_semantic_value::provenance::OccurrenceKey;
        use fsl_foundation::budget::{
            OutputAdmission, OutputAdmissionFailure, OutputAdmissionLimits,
        };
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
}
use super::{
    interface_mismatch, interface_mismatch_over, InterfaceMismatch, MismatchClauseFairness,
    MismatchFacts, MismatchNeed, MismatchReason, MismatchRefusal, MismatchSupply,
};
use filament_contract_model::{
    NativeJoinBudget, NativeJoinChargeKind, NativeJoinLocus, NativeJoinLocusSource,
};
use filament_exact::Identifier;
use filament_semantic_value::fairness::{FairnessGranularity, FairnessKind};
use fsl_semantics::check::{ClauseConstraint, ClauseRef, SlotRole};
