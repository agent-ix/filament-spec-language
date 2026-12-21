// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-530, FR-940: the planner declaration of an authenticated composition.

use filament_contract_model::{NativeJoinLocus, NativeJoinLocusSource};
use filament_exact::{Bounds, Stop, StorageBudget, StorageLease};
use fsl_semantics::check::CompositionRule;
use ix_trace_rs::implements;

use super::{ItemRole, PackageComposition, PackageCompositionRefusal, PlannerDeclaration};

/// Why an authenticated composition yields no planner declaration.
#[derive(Debug, thiserror::Error)]
pub enum AdmittedDeclarationRefusal {
    /// The actual rule is routed to a composition-capable provider instead.
    #[error("the rule `{0}` is not settled by the planner")]
    NotPlannerLocal(&'static str),
    /// Original cyclic, authenticated mismatch or native projection refusal.
    #[error(transparent)]
    Composition(Box<PackageCompositionRefusal>),
    /// The owning package's state-clause declarations refused projection.
    #[error("component contract projection failed: {0:?}")]
    Contract(fsl_package::BareSelectionFailure),
    /// A prepaid declaration output buffer could not reserve storage.
    #[error(transparent)]
    Allocation(#[from] std::collections::TryReserveError),
}

impl From<PackageCompositionRefusal> for AdmittedDeclarationRefusal {
    fn from(refusal: PackageCompositionRefusal) -> Self {
        Self::Composition(Box::new(refusal))
    }
}

fn stopped(stop: Stop) -> AdmittedDeclarationRefusal {
    PackageCompositionRefusal::Stopped {
        stop,
        locus: Some(NativeJoinLocus {
            source: NativeJoinLocusSource::Package,
            form: "admitted_planner_declaration",
        }),
    }
    .into()
}

/// Observe the original operation's cancellation and bounds before a step.
fn poll(bounds: &Bounds) -> Result<(), AdmittedDeclarationRefusal> {
    bounds.poll().map_err(stopped)
}

/// Lease `bytes` of the declaration's new output from the original storage
/// owner before they are allocated.
fn reserve(
    bounds: &Bounds,
    storage: &StorageBudget,
    bytes: usize,
) -> Result<StorageLease, AdmittedDeclarationRefusal> {
    poll(bounds)?;
    let bytes = u64::try_from(bytes).map_err(|_| {
        stopped(Stop::Physical(filament_exact::PhysicalStop::Capacity {
            requested: filament_exact::Needed::Unrepresentable,
        }))
    })?;
    storage.reserve(bytes).map_err(stopped)
}

impl PlannerDeclaration {
    /// Derive the actual admitted composition selected by its structural node,
    /// using the invocation's bounds and storage throughout.
    ///
    /// # Errors
    /// The original bounded owner resolution or declaration refusal.
    #[implements("FSpec-FR-492-AC-18", "FSpec-FR-492-AC-19")]
    pub fn from_admitted_node(
        owner: &fsl_package::BarePackage<'_>,
        node: &filament_exact::NodeKey,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, AdmittedDeclarationRefusal> {
        let composition = PackageComposition::from_node(owner, node, bounds, storage)?;
        Self::from_admitted(composition, bounds, storage)
    }

    /// Move authenticated package composition facts into their planner declaration.
    ///
    /// Like the source factory, this refuses a non-`assume-guarantee` rule
    /// before a cycle. It then recomputes the mismatch from the composition's
    /// actual retained clause and supply facts, before moving any field. No
    /// provider witness or caller-supplied mismatch is an authority.
    ///
    /// The package projection already built its node, package identity,
    /// environment, supplies and slot payloads; these are moved without
    /// copying. This call observes the original operation's cancellation
    /// before each step and leases its rule spelling and derived-slot buffer
    /// from the original storage owner before allocating them.
    ///
    /// # Errors
    ///
    /// The original rule/cycle refusal, authenticated mismatch refusal, the
    /// original operation's stop, or an allocation failure.
    pub fn from_admitted(
        composition: PackageComposition<'_, '_>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, AdmittedDeclarationRefusal> {
        poll(bounds)?;
        if composition.rule() != CompositionRule::AssumeGuarantee {
            return Err(AdmittedDeclarationRefusal::NotPlannerLocal(
                composition.rule().as_str(),
            ));
        }
        if !composition.cycles().is_empty() {
            return Err(PackageCompositionRefusal::Cyclic.into());
        }
        let mismatch = composition.interface_mismatch_bounded(bounds, storage)?;

        let spelling = composition.rule().as_str();
        let mut output = reserve(bounds, storage, spelling.len())?;
        let mut rule = String::new();
        rule.try_reserve_exact(spelling.len())?;
        rule.push_str(spelling);

        let count = composition.slots.len();
        let mut slots = Vec::new();
        if count != 0 {
            let lease = reserve(
                bounds,
                storage,
                count.saturating_mul(std::mem::size_of::<super::DerivedSlot>()),
            )?;
            output
                .merge(lease)
                .expect("one storage owner backs the declaration output");
            slots.try_reserve_exact(count)?;
        }
        let contracts = component_contracts(&composition, bounds, storage)?;
        for slot in composition.slots {
            slots.push(slot.derived);
        }
        Ok(Self {
            original_requests: Default::default(),
            public_original_requests: Default::default(),
            role: ItemRole::Composition,
            node: composition.node,
            package: composition.package,
            rule: Some(rule),
            composition_profile: None,
            cyclic: !composition.cycles.is_empty(),
            cycle_guarantees: Vec::new(),
            cycle_guarantee_slots: Vec::new(),
            clause: None,
            relation_sources: Vec::new(),
            relation_node: None,
            environment: composition.environment,
            slots,
            supplies: composition.supplies,
            mismatch,
            contracts,
        })
    }
}

/// The effective operation contracts of each `component-guarantee` slot's
/// component package, read from the package that owns the slot's clause
/// (FSpec FR-176 "Shared subject"), observing the original operation's
/// cancellation before each package read.
#[implements("FSpec-FR-176-AC-10")]
fn component_contracts(
    composition: &PackageComposition<'_, '_>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<super::declaration::Contracts, AdmittedDeclarationRefusal> {
    use filament_checked::model::observation::Observation;
    use filament_semantic_value::temporal::StateClauseKind;
    let mut contracts = super::declaration::Contracts::new();
    for (index, slot) in composition.slots.iter().enumerate() {
        if slot.derived.role != super::SlotRole::ComponentGuarantee {
            continue;
        }
        let Some(clause) = slot.guarantee.and_then(|at| composition.clauses.get(at)) else {
            continue;
        };
        let declared = clause
            .owner
            .state_clause_declarations(bounds, storage)
            .map_err(|failure| match failure.into_stop() {
                Ok(stop) => stopped(stop),
                Err(failure) => AdmittedDeclarationRefusal::Contract(failure),
            })?;
        poll(bounds)?;
        let read = declared
            .into_iter()
            .filter_map(|clause| match clause.observation {
                Observation::Pre => Some((StateClauseKind::Precondition, clause.identity)),
                Observation::Post => Some((StateClauseKind::Postcondition, clause.identity)),
                _ => None,
            });
        contracts.insert(index, super::ag1::contracts_of(read));
    }
    Ok(contracts)
}

#[cfg(test)]
mod admitted_declaration_tests {
    use filament_contract_model::NativeJoinBudget;
    use super::super::admitted_fixture::{AdmittedCompositionFixture, CompositionCase};
    use super::super::{DeclarationRefusal, EnvSupplies, MismatchReason};
    use super::*;
    use fsl_package::{AnalysisView, BarePackage};

    /// A test root context with `visits` discrete visits and `storage` live
    /// bytes.
    fn ledger(visits: u64, storage: u64) -> NativeJoinBudget {
        NativeJoinBudget::new(visits, storage)
    }

    fn projection<'a, 'p>(
        bare: &'a BarePackage<'p>,
        budget: &mut NativeJoinBudget,
    ) -> PackageComposition<'a, 'a> {
        let named = bare.claim_name("Sys").expect("the actual composition name");
        let view = bare
            .composition(&named.declaration, budget.bounds(), budget.storage())
            .expect("bounded authenticated composition");
        PackageComposition::from_view(bare, &view, budget.bounds(), budget.storage()).expect("actual paid projection")
    }

    fn same_declaration(actual: &PlannerDeclaration, expected: &PlannerDeclaration) {
        assert_eq!(actual.role, expected.role);
        assert_eq!(actual.node, expected.node);
        assert_eq!(actual.package, expected.package);
        assert_eq!(actual.rule, expected.rule);
        assert!(actual.clause.is_none() && expected.clause.is_none());
        assert_eq!(actual.relation_sources, expected.relation_sources);
        assert_eq!(actual.relation_node, expected.relation_node);
        assert_eq!(actual.supplies, expected.supplies);
        assert_eq!(actual.mismatch, expected.mismatch);
        assert_eq!(actual.environment.len(), expected.environment.len());
        for (actual, expected) in actual.environment.iter().zip(&expected.environment) {
            assert_eq!(actual.name, expected.name);
            assert_eq!(actual.supplier, expected.supplier);
            match (&actual.supplies, &expected.supplies) {
                (EnvSupplies::Fairness(actual), EnvSupplies::Fairness(expected)) => {
                    assert_eq!(actual.constraint, expected.constraint);
                    assert_eq!(actual.operation, expected.operation);
                }
                (EnvSupplies::Assumption(actual), EnvSupplies::Assumption(expected)) => {
                    assert_eq!(actual, expected)
                }
                _ => panic!("the original environment supply kind is retained"),
            }
        }
        assert_eq!(actual.slots.len(), expected.slots.len());
        for (actual, expected) in actual.slots.iter().zip(&expected.slots) {
            assert_eq!(actual.role, expected.role);
            assert_eq!(actual.key, expected.key);
            assert_eq!(actual.backing, expected.backing);
            assert_eq!(actual.constraint, expected.constraint);
            assert_eq!(actual.operation, expected.operation);
            assert_eq!(actual.premise_subject, expected.premise_subject);
            assert_eq!(actual.peer_clause, expected.peer_clause);
            assert_eq!(actual.peer_occurrence, expected.peer_occurrence);
            assert_eq!(actual.source, expected.source);
        }
    }

    /// Trace: FR-530-AC-1, FR-940-AC-1, FR-1044-AC-14
    #[test]
    fn admitted_declarations_move_paid_facts_equal_to_actual_source_declarations() {
        for (case, expected_mismatch) in [
            (CompositionCase::Acyclic, None),
            (CompositionCase::UnusedSupply, None),
            (CompositionCase::StepBounded, None),
            (
                CompositionCase::MissingInterface,
                Some((4, MismatchReason::Absent)),
            ),
            (
                CompositionCase::MissingSupply,
                Some((5, MismatchReason::Weaker)),
            ),
        ] {
            let fixture = AdmittedCompositionFixture::new(case);
            let mut budget = ledger(10_000_000, 10_000_000);
            let bare = fixture.bare(&mut budget).unwrap();
            let projected = projection(&bare, &mut budget);
            let expected =
                PlannerDeclaration::from_package(&fixture.source, projected.node()).unwrap();
            let package_buffer = projected.package.as_ptr();
            let supply_buffer = projected.supplies.as_ptr();
            let actual = PlannerDeclaration::from_admitted(projected, budget.bounds(), budget.storage())
                .unwrap();
            same_declaration(&actual, &expected);
            assert_eq!(actual.role, ItemRole::Composition);
            assert_eq!(actual.rule.as_deref(), Some("assume-guarantee"));
            assert_eq!(actual.package, "test/composition");
            assert_eq!(
                actual.package.as_ptr(),
                package_buffer,
                "paid package identity is moved, not copied"
            );
            assert_eq!(
                actual.supplies.as_ptr(),
                supply_buffer,
                "paid supplied constraints keep their owned buffer"
            );
            assert_eq!(
                actual
                    .mismatch
                    .as_ref()
                    .map(|mismatch| (mismatch.premise, mismatch.reason)),
                expected_mismatch
            );
            if let Some(mismatch) = &actual.mismatch {
                assert_eq!(mismatch.component, "Producer");
                let source_clause = fixture.source.checker_record().compositions()[0]
                    .clauses()
                    .iter()
                    .find(|clause| {
                        clause.reference.component == "Producer" && clause.reference.name == "Sends"
                    })
                    .unwrap();
                assert_eq!(mismatch.interface, source_clause.reference.node);
            }
        }
    }

    /// Trace: FR-530-AC-1, FR-1044-AC-6
    #[test]
    fn admitted_declaration_preserves_nonlocal_rule_before_cycle_refusal() {
        for (case, nonlocal) in [
            (CompositionCase::Cyclic, false),
            (CompositionCase::InterfaceCyclic, true),
        ] {
            let fixture = AdmittedCompositionFixture::new(case);
            let mut budget = ledger(10_000_000, 10_000_000);
            let bare = fixture.bare(&mut budget).unwrap();
            let projected = projection(&bare, &mut budget);
            assert_eq!(projected.cycles().len(), 1);
            assert!(projected.slots().is_empty());
            assert!(projected
                .clauses()
                .iter()
                .all(|clause| clause.form.is_none()));
            let source = PlannerDeclaration::from_package(&fixture.source, projected.node());
            let before = budget.storage().live();
            let actual = PlannerDeclaration::from_admitted(projected, budget.bounds(), budget.storage());
            if nonlocal {
                assert!(matches!(
                    source,
                    Err(DeclarationRefusal::NotPlannerLocal("interface"))
                ));
                assert!(matches!(
                    actual,
                    Err(AdmittedDeclarationRefusal::NotPlannerLocal("interface"))
                ));
            } else {
                assert!(matches!(source, Err(DeclarationRefusal::Cyclic)));
                assert!(matches!(
                    actual,
                    Err(AdmittedDeclarationRefusal::Composition(refusal))
                        if matches!(refusal.as_ref(), PackageCompositionRefusal::Cyclic)
                ));
            }
            assert_eq!(
                budget.storage().live(),
                before,
                "guards do not prepare mismatch facts or outputs"
            );
        }
    }

    /// Trace: FR-530-AC-1, FR-940-AC-1
    #[test]
    fn admitted_declaration_keeps_the_original_operations_stop() {
        let fixture = AdmittedCompositionFixture::new(CompositionCase::Acyclic);
        let mut setup = ledger(10_000_000, 10_000_000);
        let bare = fixture.bare(&mut setup).unwrap();

        // A cancelled operation stops at the declaration's first step with
        // its cause and locus kept.
        let cancel = filament_exact::Cancel::new();
        let bounds =
            filament_exact::Bounds::new(fsl_replay_spine::route::test_limits(), cancel.clone());
        let owner = filament_exact::StorageBudget::new(
            filament_exact::StorageClass::Workspace,
            10_000_000,
        );
        let mut cancelled = ledger(10_000_000, 10_000_000).with_execution(&bounds, &owner);
        let projected = projection(&bare, &mut setup);
        cancel.cancel(filament_exact::CancelCause::Deadline);
        let refusal = PlannerDeclaration::from_admitted(
            projected, cancelled.bounds(), cancelled.storage(),
        )
        .unwrap_err();
        let AdmittedDeclarationRefusal::Composition(refusal) = refusal else {
            panic!("the stop is kept as a composition stop");
        };
        assert!(
            matches!(
                refusal.as_ref(),
                PackageCompositionRefusal::Stopped {
                    stop: Stop::Cancelled {
                        cause: filament_exact::CancelCause::Deadline
                    },
                    locus: Some(NativeJoinLocus {
                        form: "admitted_planner_declaration",
                        ..
                    }),
                }
            ),
            "{refusal:?}"
        );

        // A storage owner with no room stops the declaration with the kernel
        // storage stop, never an allocation or member refusal.
        let mut no_room = ledger(10_000_000, 0);
        let projected = projection(&bare, &mut setup);
        let refusal = PlannerDeclaration::from_admitted(
            projected, no_room.bounds(), no_room.storage(),
        )
        .unwrap_err();
        let AdmittedDeclarationRefusal::Composition(refusal) = refusal else {
            panic!("the stop is kept as a composition stop");
        };
        assert!(
            matches!(
                refusal.as_ref(),
                PackageCompositionRefusal::Stopped {
                    stop: Stop::Physical(filament_exact::PhysicalStop::WorkspaceLimit { .. }),
                    ..
                }
            ),
            "{refusal:?}"
        );
        assert_eq!(no_room.storage().live(), 0);
    }
}
