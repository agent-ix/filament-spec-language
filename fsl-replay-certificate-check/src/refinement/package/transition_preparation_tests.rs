// SPDX-License-Identifier: AGPL-3.0-or-later
//! Funded package preparation of genuine compiler-emitted transitions.

use super::*;
use crate::refinement_cas::{key, packages, Variant, CAS, SPEC};
use filament_contract_model::{
    CheckedNativeTraversalBudget, CheckedNodeKind, CheckedTraversalBudgetError, NativeJoinBudget,
    NativeJoinChargeKind, NativeJoinLocus, NativeJoinLocusSource, StateForm,
};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_foundation::SourceIdentity;
use fsl_package_base::{wire_id::WireGraph, CheckedPackage, V2ReadLimits};
use fsl_package_read::{input_preparation::InputPreparationStop, ImportedClauseFailure};
use fsl_semantics::{
    check::PackageDeclarations,
    model::{
        accounting::ModelNormalizationLimits,
        intake::{admit_unit, ModelPackageInput},
    },
};

fn compile() -> (CheckedPackage, ModelPackageInput) {
    let models = packages(Variant {
        peek: false,
        ..Variant::CAS
    });
    let source = format!(
        r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile inf = "filament.temporal.infinite-trace/v1";
profile p = "filament.protocol.finite-global/v1";
model Spec = "{SPEC}";
model Impl = "{CAS}";
bound CounterBound on Impl::counters [3]
post ClearA using v on Impl::Counter::retryA {{ not self.busyA }}
post ClearB using v on Impl::Counter::retryB {{ not self.busyB }}
protocol Once using p over (c: Spec::Counter) on origin {{
role w on Spec::Counter; scheduling adversarial;
run sequence Main {{
attempt a by w on Spec::Counter::inc contracts [] as (r1: Spec::Counter) {{ true }};
}}
finish Done as (d: Boolean) {{ true }};
}}
refinement Clear using inf abstract Spec::Once concrete Impl {{
population Spec::counters from Impl::counters;
object Spec::Counter from Impl::Counter {{ value = self.value; }}
step Impl::Counter::commitA -> Spec::Counter::inc(self);
step Impl::Counter::commitB -> Spec::Counter::inc(self);
step Impl::Counter::beginA -> stutter;
step Impl::Counter::beginB -> stutter;
step Impl::Counter::retryA -> stutter;
step Impl::Counter::retryB -> stutter;
}}"#
    );
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        SourceIdentity::new("agent-ix", "boolean-transitions"),
        "transitions.native",
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("native syntax parses");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let forms = fsl_forms::build_unit(&parsed).expect("native unit forms");
    let selections = admit_unit(
        &forms.selections().models,
        &models,
        ModelNormalizationLimits::default(),
    )
    .expect("the selected counter model documents admit");
    let checked = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_string(),
        forms,
        selections,
        Vec::new(),
    )
    .expect("the unit assembles")
    .with_refinement_internals(
        serde_json::json!([{"refinement": "Clear", "internal": ["Spec::Once::Done"]}]),
    )
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &fsl_eval::value::S6aRewardEvaluator,
    )
    .expect("the native refinement and both original postconditions check");
    (CheckedPackage::link(checked), models)
}

#[test]
#[ix_trace_rs::trace("FR-630-AC-13")]
fn two_emitted_boolean_transitions_retain_the_original_preparation_budget() {
    let (package, models) = compile();
    let emitted = fsl_replay_spine::spine::fixture_emission(&package).expect("compiler emission");
    let limits = V2ReadLimits::fixture();
    let read = fsl_package_read::source_read::read_evaluation_emission(
        &package,
        &emitted,
        fsl_semantics::library::LibraryName::new(emitted.package().name())
            .expect("library identity"),
        &models,
        limits,
        std::collections::BTreeMap::new(),
        fsl_package_read::source_read::SourceWitnessSupplier::new(&emitted),
    )
    .expect("strict admission keeps the transitions and exact authored bounds");
    let admitted = read.admitted();
    let nodes = &admitted.resolved_graph().nodes;
    assert_eq!(
        nodes
            .iter()
            .filter(|node| {
                admitted.node_kind(&node.node_id)
                    == Some(CheckedNodeKind::State(StateForm::Transition))
            })
            .count(),
        2
    );
    let data = admitted
        .checked_term_data()
        .expect("checked population authority");
    assert_eq!(data.clause_population_bounds.len(), 2);
    for row in &data.clause_population_bounds {
        assert_eq!(
            admitted.node_kind(&row.clause),
            Some(CheckedNodeKind::State(StateForm::StateClause))
        );
        let [bound] = row.bounds.as_slice() else {
            panic!("one authored population bound")
        };
        assert_eq!(bound.model.as_ref(), CAS);
        assert_eq!(bound.population.as_ref(), key(CAS, "counters").node);
        let admitted_bounds = admitted
            .clause_population_bounds(&row.clause, &row.occurrence)
            .expect("the exact clause occurrence authority")
            .collect::<Vec<_>>();
        assert_eq!(admitted_bounds.len(), 1);
        assert_eq!(admitted_bounds[0].maximum, 3);
    }
    let mut budget = limits.native_join_budget();
    let identities = fsl_package_read::source_read::identity_rows(&emitted, admitted, &mut budget)
        .expect("original identities");
    let equality = fsl_package_read::source_read::equality_witness(&emitted, admitted, &mut budget)
        .expect("original equality");
    let bare = BarePackage::new(admitted)
        .with_supply(
            fsl_package_read::bare::BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut budget,
        )
        .expect("original package joins its witnesses");
    let node = nodes
        .iter()
        .find(|node| node.semantic_form.as_ref() == "refinement")
        .expect("one refinement");
    let view = fsl_package_read::analysis_view::AnalysisView::refinement(&bare, &node.node_id)
        .expect("the admitted refinement");
    let cancel = filament_exact::Cancel::new();
    let input = PackageModelInput::of_protocol_refinements_cancellable(
        &bare,
        &[view],
        &models,
        ModelNormalizationLimits::default(),
        &cancel,
        &mut budget,
    )
    .expect("both transitions are covered by their actual operation clauses");
    let world = bare.world().expect("original model world");
    let graph = WireGraph::try_of_admitted_package_native(
        admitted,
        &mut CheckedNativeTraversalBudget::new(&mut budget, &cancel),
    )
    .expect("original structural keys");
    let prepare = |work| {
        let mut original = NativeJoinBudget::new(work, u64::MAX);
        original
            .accounted_charge(
                NativeJoinChargeKind::Work,
                7,
                NativeJoinLocus {
                    source: NativeJoinLocusSource::Package,
                    form: "selected-protocol-prefix",
                },
            )
            .unwrap();
        let structural = bare
            .first_unread_protocol_refinement_form(&[view], None, &mut original, &cancel, false)
            .expect("the original caller funds the structural pass");
        assert!(structural.is_none());
        let prefix = original.consumed();
        let result = bare.first_unread_protocol_refinement_form(
            &[view],
            Some((input.refinement_model(), &world, &graph)),
            &mut original,
            &cancel,
            false,
        );
        (result, prefix, original)
    };
    let (result, prefix, complete) = prepare(u64::MAX);
    assert!(result.expect("both transition clauses project").is_none());
    let needed = complete.consumed().work;
    assert!(prefix.work > 7 && needed > prefix.work);
    let (result, exact_prefix, exact) = prepare(needed);
    assert!(result
        .expect("exact allowance admits both covered transitions")
        .is_none());
    assert_eq!(exact_prefix, prefix);
    assert_eq!(exact.consumed(), complete.consumed());
    let (result, short_prefix, short) = prepare(needed - 1);
    assert_eq!(short_prefix, prefix);
    let Err(ImportedClauseFailure::Preparation(failure)) = result else {
        panic!("one less keeps the first native transition denial");
    };
    let Some(InputPreparationStop::Native(CheckedTraversalBudgetError::Exhausted {
        denied,
        bound,
        locus,
        paid,
    })) = failure.stop()
    else {
        panic!("typed transition denial: {failure:?}")
    };
    assert_eq!(
        locus,
        NativeJoinLocus {
            source: NativeJoinLocusSource::Package,
            form: "protocol_refinement_transition",
        }
    );
    assert_eq!(paid, short.consumed());
    assert_eq!(short.first_unpaid(), Some(denied));
    assert_eq!(short.first_unpaid_locus(), Some(locus));
    assert!(paid.work > prefix.work);
    assert_eq!(denied.kind, NativeJoinChargeKind::Work);
    assert_eq!(bound, needed - 1);
    assert_eq!(u128::from(paid.work) + denied.amount, u128::from(needed));

    let cancelled = filament_exact::Cancel::new();
    cancelled.cancel(filament_exact::CancelCause::Requested);
    let mut interrupted = NativeJoinBudget::new(needed, u64::MAX);
    interrupted
        .accounted_charge(NativeJoinChargeKind::Work, 7, locus)
        .unwrap();
    let paid_before_cancel = interrupted.consumed();
    let Err(ImportedClauseFailure::Preparation(failure)) = bare
        .first_unread_protocol_refinement_form(&[view], None, &mut interrupted, &cancelled, false)
    else {
        panic!("pre-cancelled preparation may not visit a transition");
    };
    assert!(matches!(
        failure.stop(),
        Some(InputPreparationStop::Native(CheckedTraversalBudgetError::Cancelled {
            cause: filament_exact::CancelCause::Requested, locus: stopped_at, paid, ..
        })) if stopped_at == locus && paid == paid_before_cancel
    ));
    assert_eq!(interrupted.consumed(), paid_before_cancel);
    eprintln!(
        "two emitted transitions; original prefix {prefix:?}; exact {needed} work; first unpaid {denied:?} after {paid:?} at {locus:?}"
    );
}
