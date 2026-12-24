// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared runner sequencing with real source/admission/evaluation. The host
//! decorates native calls; it does not substitute a clause result or qualify
//! the separate diagnostic Host's complete metadata cost schedule.

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::mem::size_of;

use filament_checked::model::observation::Observation as ClauseObservation;
use filament_eval::{CallFailure, FamilyOutcome};
use filament_exact::{Bounds, Cancel, CancelCause, Outcome, Stop, Value};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use filament_semantic_value::declaration::TypeEnvironment;
use fsl_foundation::budget::{BudgetStop, DiagnosticBudget};
use fsl_package::CheckedPackage;
use fsl_semantics::check::PackageDeclarations;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::observation::{
    admit_observations, AdmittedObservations, AnchorKind, ClauseFacts, ClauseSelection,
    ClauseSelectionInput, DocumentRef, ObservationLimits, Provisions, SelectedAnchor,
    SelectedObject,
};
use ix_trace_rs::trace;

use super::super::native_allocation_tests::{test_bounds, test_context};
use super::{run_group, verdict, ClauseHost, ClauseSetEntry, ClauseSetOutcome, ClauseSetPolicy};
use crate::context::EvalContext;
use crate::value::{CheckedPackageEvaluation, ClauseEvaluation};
use fsl_foundation::QualifiedName;

fn fixture(run: impl FnOnce(&CheckedPackage, &[(QualifiedName, AdmittedObservations)])) {
    let (bounds, storage) = crate::test_support::context();
    let models = fsl_model_intake::package_input(
        [
            include_bytes!("../../../../../examples/config-version/model.semantic-ir.json")
                .as_slice(),
        ],
        &bounds,
        &storage,
    )
    .expect("original selected model");
    let parser = fsl_cst::ParserContext::new();
    let parsed = fsl_cst::parse(
        &parser,
        fsl_foundation::SourceIdentity::new("test", "clause-result-preparation"),
        "clause-result-preparation.native",
        br#"language "ix:native" edition "1-draft";
profile v = "filament.model.complete/v1";
model M = "example/config-version";
invariant AlphaFalse using v on M::ConfigVersion at current { self.versionNumber < 0 }
invariant BetaTrue using v on M::ConfigVersion at current { true }
"#,
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("authored clauses parse");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("original forms");
    let selected = fsl_semantics::model::intake::admit_unit(
        &unit.selections().models,
        &models,
        ModelNormalizationLimits::default(),
        &bounds,
        &storage,
    )
    .expect("original admitted model selection");
    let graph = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "clause-result-preparation".to_owned(),
        unit,
        selected,
        Vec::new(),
        &bounds,
        &storage,
    )
    .expect("original declarations")
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &crate::value::S6aRewardEvaluator,
    )
    .expect("original clauses check");
    let identity = DocumentRef {
        authority: "test".to_owned(),
        identity: "clause-state".to_owned(),
    };
    let snapshot = serde_json::to_vec(&serde_json::json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": "clause-state"},
        "observation": "current", "model": {"identity": "example/config-version"},
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": [{"population": "ix://example/config-version/config_history",
            "complete": true, "objects": [{"key": "c1", "type": "ix://example/config-version/ConfigVersion",
                "fields": {"versionNumber": {"integer": "1"}, "parent": {"absent": {}}}}]}]
    })).expect("actual snapshot document");
    let snapshots = BTreeMap::from([(identity.clone(), snapshot)]);
    let invocations = BTreeMap::new();
    let mut clauses = Vec::new();
    for name in ["AlphaFalse", "BetaTrue"] {
        let clause = graph
            .checked()
            .state_clause(name)
            .expect("original checked clause");
        let observed = admit_observations(
            graph.checked().model_selections(),
            graph.scope().types(),
            &ClauseFacts {
                identity: clause.identity().clone(),
                kind: clause.kind(),
                context: clause.context().clone(),
                operation: None,
                operations: Default::default(),
                named_populations: fsl_semantics::source::state_clause_named_reads(clause),
                read_members: None,
            },
            &models,
            ModelNormalizationLimits::default(),
            &Provisions {
                snapshots: &snapshots,
                invocations: &invocations,
            },
            &ClauseSelection {
                name: name.to_owned(),
                input: ClauseSelectionInput::Current {
                    snapshot: identity.clone(),
                    anchor: SelectedAnchor {
                        kind: AnchorKind::Initialization,
                        name: "start".to_owned(),
                    },
                    self_object: Some(SelectedObject {
                        population: fsl_semantics::model::key::PopulationKey::decode(
                            "ix://example/config-version/config_history".to_owned(),
                        ),
                        key: "c1".to_owned(),
                    }),
                },
            },
            ObservationLimits::default(),
            &bounds,
            &storage,
        )
        .expect("actual checked clause observation admission");
        clauses.push((
            QualifiedName::unqualified(name, &bounds, &storage).expect("native name"),
            observed,
        ));
    }
    run(&CheckedPackage::link(graph), &clauses);
}

/// A forwarding real source host with a real slot-admission owner. Owned names
/// use the ordinary native Clone contract; name cost qualification belongs to
/// the actual diagnostic Host. No body result is injected or synthesized.
struct Host<'a> {
    package: &'a CheckedPackage,
    prepared: bool,
    slots: Option<&'a DiagnosticBudget>,
    cancel_after_body: bool,
    ctx: RefCell<EvalContext<'a>>,
    first: RefCell<Option<BudgetStop>>,
    events: RefCell<Vec<&'static str>>,
    bodies: Cell<usize>,
    native_verdict: Cell<Option<ClauseSetOutcome>>,
}
impl<'a> Host<'a> {
    fn new(
        package: &'a CheckedPackage,
        prepared: bool,
        slots: Option<&'a DiagnosticBudget>,
        bounds: &'a Bounds,
    ) -> Self {
        Self {
            package,
            prepared,
            slots,
            cancel_after_body: false,
            ctx: RefCell::new(test_context(bounds)),
            first: RefCell::new(None),
            events: RefCell::new(Vec::new()),
            bodies: Cell::new(0),
            native_verdict: Cell::new(None),
        }
    }
}
impl ClauseSetPolicy for Host<'_> {
    type Input = AdmittedObservations;
    type Evaluation = ClauseEvaluation;
    type Entry = ClauseSetEntry;
    fn entry(&self, name: QualifiedName, evaluation: Self::Evaluation) -> Self::Entry {
        ClauseSetEntry { name, evaluation }
    }
    fn split_entry(&self, entry: Self::Entry) -> (QualifiedName, Self::Evaluation) {
        (entry.name, entry.evaluation)
    }
    fn allocation_failed(&self, original: &Self::Evaluation) -> bool {
        super::allocation_failed(original)
    }
    fn verdict(&self, original: &Self::Evaluation) -> ClauseSetOutcome {
        let result = verdict(original);
        self.native_verdict.set(Some(result));
        result
    }
    fn prepare_result_capacity<T>(&self, values: &mut Vec<T>) -> Result<(), CallFailure> {
        self.events.borrow_mut().push("capacity");
        values
            .try_reserve_exact(1)
            .expect("actual small capacity preflight");
        Ok(())
    }
    fn prepare_name(&self, name: &QualifiedName) -> Result<Option<QualifiedName>, CallFailure> {
        if self.prepared {
            self.clone_name(name).map(Some)
        } else {
            Ok(None)
        }
    }
    fn clone_name(&self, name: &QualifiedName) -> Result<QualifiedName, CallFailure> {
        self.events.borrow_mut().push("name");
        Ok(name.clone())
    }
    fn before_push<T>(&self, values: &mut Vec<T>) -> Result<(), CallFailure> {
        self.events.borrow_mut().push("slot");
        let Some(owner) = self.slots else {
            return Ok(());
        };
        if let Err(original) = owner.retain(u64::try_from(size_of::<T>()).expect("native slot")) {
            self.first.borrow_mut().get_or_insert(original);
            return Err(CallFailure::Fault(InternalFault::new(
                "test",
                "original-slot-admission-unwind",
            )));
        }
        values
            .try_reserve_exact(1)
            .expect("actual small test slot reservation");
        Ok(())
    }
    fn clause_observation(
        &self,
        name: &QualifiedName,
        observations: &AdmittedObservations,
    ) -> Result<ClauseObservation, CallFailure> {
        <CheckedPackage as ClauseHost>::clause_observation(
            self.package,
            name,
            observations,
            self.package.checker_record().scope().types(),
            &self.ctx.borrow(),
        )
    }
    fn clause_using(
        &self,
        name: &QualifiedName,
        observations: &AdmittedObservations,
        types: &TypeEnvironment,
    ) -> Result<Self::Evaluation, CallFailure> {
        self.events.borrow_mut().push("body");
        self.bodies.set(self.bodies.get() + 1);
        let original = <CheckedPackage as ClauseHost>::clause(
            self.package,
            name,
            observations,
            types,
            &mut self.ctx.borrow_mut(),
        );
        if self.cancel_after_body {
            self.slots
                .expect("this control supplied the real slot owner")
                .cancel(CancelCause::Requested);
        }
        original
    }
}

#[trace("FR-226-AC-13", "FR-107-AC-18")]
#[test]
fn clause_result_capacity_precedes_body_and_ready_slots_follow_actual_native_results() {
    fixture(|package, clauses| {
        let group: Vec<_> = clauses
            .iter()
            .map(|(name, observed)| (name, observed))
            .collect();
        for stopped in [false, true] {
            let owner = DiagnosticBudget::new(
                1_000_000,
                crate::test_support::value_limits(),
                &Cancel::new(),
            );
            let cancel = Cancel::new();
            if stopped {
                cancel.cancel(CancelCause::Requested);
            }
            let bounds = Bounds::new(*test_bounds().limits(), cancel);
            let host = Host::new(package, true, Some(&owner), &bounds);
            let mut results = Vec::new();
            let mut seen = Vec::new();
            let complete = run_group(
                &host,
                &group,
                package.checked().scope().types(),
                true,
                &mut results,
                &mut seen,
            )
            .expect("adequate ready-slot owner");
            assert!(!complete);
            assert_eq!(host.bodies.get(), 1);
            assert_eq!(results.len(), 1);
            assert_eq!(seen.len(), 1);
            assert_eq!(results[0].name, clauses[0].0);
            assert_eq!(
                *host.events.borrow(),
                ["name", "capacity", "capacity", "body", "slot", "slot"]
            );
            assert!(host.first.borrow().is_none());
            if stopped {
                assert_eq!(
                    seen[0],
                    ClauseSetOutcome::Incomplete,
                    "native set outcome for stopped={stopped}"
                );
                assert!(matches!(
                    &results[0].evaluation.evaluation.outcome,
                    FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Cancelled {
                        cause: CancelCause::Requested
                    }))
                ));
                assert_eq!(super::combine(&seen), super::ClauseSetOutcome::Incomplete);
            } else {
                assert!(seen[0] == ClauseSetOutcome::False);
                assert_eq!(super::combine(&seen), super::ClauseSetOutcome::False);
                assert!(matches!(
                    results[0].evaluation.evaluation.outcome,
                    FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(false)))
                ));
            }
        }
    });
}

#[trace("FR-226-AC-13")]
#[test]
fn clause_result_zero_grant_never_debits_an_unproduced_future_slot() {
    fixture(|package, clauses| {
        let owner = DiagnosticBudget::new(0, crate::test_support::value_limits(), &Cancel::new());
        let bounds = test_bounds();
        let host = Host::new(package, true, Some(&owner), &bounds);
        let group = [(&clauses[0].0, &clauses[0].1)];
        let mut results = Vec::new();
        let mut seen = Vec::new();
        assert!(run_group(
            &host,
            &group,
            package.checked().scope().types(),
            true,
            &mut results,
            &mut seen
        )
        .is_err());
        assert_eq!(
            host.bodies.get(),
            1,
            "capacity preflight owns no future result LEN"
        );
        assert!(host.native_verdict.get() == Some(ClauseSetOutcome::False));
        assert!(results.is_empty());
        assert!(seen.is_empty());
        assert_eq!(
            *host.events.borrow(),
            ["name", "capacity", "capacity", "body", "slot"]
        );
        assert!(
            matches!(&*host.first.borrow(), Some(BudgetStop::Limit(original)) if original.setting() == fsl_foundation::Setting::AnalysisRetainedBytes && original.configured_bound() == 0 && original.actual() == u128::try_from(size_of::<ClauseSetEntry>()).unwrap())
        );
        assert_eq!(owner.usage().retained_bytes, 0);
    });
}

#[trace("FR-107-AC-18")]
#[test]
fn ordinary_clause_result_order_and_names_keep_the_existing_native_sequence() {
    fixture(|package, clauses| {
        let bounds = test_bounds();
        let host = Host::new(package, false, None, &bounds);
        let group: Vec<_> = clauses
            .iter()
            .map(|(name, observed)| (name, observed))
            .collect();
        let mut results = Vec::new();
        let mut seen = Vec::new();
        assert!(run_group(
            &host,
            &group,
            package.checked().scope().types(),
            false,
            &mut results,
            &mut seen
        )
        .unwrap());
        assert_eq!(
            *host.events.borrow(),
            ["body", "slot", "name", "slot", "body", "slot", "name", "slot"]
        );
        assert!(seen == [ClauseSetOutcome::False, ClauseSetOutcome::True]);
        assert_eq!(super::combine(&seen), super::ClauseSetOutcome::False);
        let ordinary_entries: Vec<_> = clauses
            .iter()
            .map(|(name, observed)| (name.clone(), observed))
            .collect();
        let ordinary = package
            .evaluate_clause_set(&ordinary_entries, &mut test_context(&bounds))
            .expect("unchanged ordinary owner and source evaluator");
        assert_eq!(ordinary.outcome, super::ClauseSetOutcome::False);
        assert_eq!(ordinary.results.len(), results.len());
        for (actual, ordinary) in results.iter().zip(&ordinary.results) {
            assert_eq!(actual.name, ordinary.name);
            assert!(verdict(&actual.evaluation) == verdict(&ordinary.evaluation));
        }
    });
}
