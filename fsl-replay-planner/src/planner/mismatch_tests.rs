// SPDX-License-Identifier: AGPL-3.0-or-later
#[cfg(test)]
mod mismatch_budget_tests {
    use super::super::admitted_fixture::{AdmittedCompositionFixture, CompositionCase};
    use super::super::tests::{constraint, node_in};
    use super::*;
    use ix_trace_rs::trace;

    fn decide(facts: MismatchFacts<'_>) -> Result<Option<InterfaceMismatch>, MismatchRefusal> {
        let context = fsl_replay_base::test_support::prelude::FixtureContext::new();
        interface_mismatch_bounded(facts, context.bounds(), context.storage())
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
            operation: identifier("inc"),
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
            decide(facts).unwrap(),
            witness(&pings, 4, MismatchReason::Absent)
        );
        assert_eq!(
            decide(
                MismatchFacts {
                    declared: &[],
                    ..facts
                },
            )
            .unwrap(),
            witness(&fenced, 3, MismatchReason::Absent)
        );
        let both = [&fenced, &pings];
        assert_eq!(
            decide(
                MismatchFacts {
                    declared: &both,
                    ..facts
                },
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
            decide(
                MismatchFacts {
                    needs: &repeated,
                    ..facts
                },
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
                decide(facts).unwrap(),
                witness(&original, 7, MismatchReason::Absent)
            );
        }
        let context = node_in("producer", "Counter");
        let foreign = node_in("other-owner", "Counter");
        let operation = identifier("inc");
        let other_operation = identifier("other");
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
                decide(facts).unwrap(),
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
        let operation = identifier("inc");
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
                    decide(facts).unwrap(),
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
            // A storage owner with no room still settles: no owned output
            // means no output lease.
            let context = fsl_replay_base::test_support::prelude::FixtureContext::new();
            let storage = StorageBudget::new(StorageClass::Workspace, 0);
            assert_eq!(interface_mismatch_bounded(facts, context.bounds(), &storage).unwrap(), None);
            assert_eq!(storage.live(), 0);
        }
    }

    /// Trace: FR-1044-AC-14
    #[test]
    fn mismatch_witness_is_found_and_a_storage_owner_without_room_refuses_it() {
        let mut peer = peer("Sends");
        peer.component = "Produçer".into();
        let context = node_in("producer", "Counter");
        let operation = identifier("inc");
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
        let context = fsl_replay_base::test_support::prelude::FixtureContext::new();
        let expected = witness(&peer, 3, MismatchReason::Weaker);
        assert_eq!(
            interface_mismatch_bounded(facts, context.bounds(), context.storage()).unwrap(),
            expected
        );
        assert_eq!(context.storage().live(), 0, "the witness lease ends with the call");
        // The witness owns its component name; a storage owner with no room
        // refuses it before copying.
        let no_room = StorageBudget::new(StorageClass::Workspace, 0);
        assert!(matches!(
            interface_mismatch_bounded(facts, context.bounds(), &no_room),
            Err(MismatchRefusal::Stopped(filament_exact::Stop::Physical(
                filament_exact::PhysicalStop::WorkspaceLimit { bound: 0, .. }
            )))
        ));
        assert_eq!(no_room.live(), 0);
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
            decide(facts).unwrap(),
            None
        );
    }
}
use super::{
    interface_mismatch, interface_mismatch_bounded, InterfaceMismatch, MismatchClauseFairness,
    MismatchFacts, MismatchNeed, MismatchReason, MismatchRefusal, MismatchSupply,
};
use super::test_values::identifier;
use filament_exact::{NodeKey, StorageBudget, StorageClass};
use filament_semantic_value::fairness::{FairnessGranularity, FairnessKind};
use fsl_semantics::check::{ClauseConstraint, ClauseRef, SlotRole};
