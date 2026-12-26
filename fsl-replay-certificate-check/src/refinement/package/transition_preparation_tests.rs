// SPDX-License-Identifier: AGPL-3.0-or-later
//! Funded package preparation of genuine compiler-emitted transitions.

use super::*;
use crate::refinement_cas::{key, packages, Variant, CAS, SPEC};
use filament_contract_model::{CheckedNodeKind, StateForm};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_foundation::SourceIdentity;
use fsl_package_base::{CheckedPackage, V2ReadLimits};
use fsl_package_read::ImportedClauseFailure;
use fsl_replay_base::test_support::prelude::*;
use fsl_semantics::{
    check::PackageDeclarations,
    model::{
        accounting::ModelNormalizationLimits,
        intake::{admit_unit, ModelPackageInput},
    },
};

fn compile() -> (CheckedPackage, ModelPackageInput) {
    let fixture = FixtureContext::new();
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
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("the selected counter model documents admit");
    let checked = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_string(),
        forms,
        selections,
        Vec::new(),
        fixture.bounds(),
        fixture.storage(),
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
fn two_emitted_boolean_transitions_are_covered_and_cancellation_is_preserved() {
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
        &filament_exact::Cancel::new(),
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
    let fixture = crate::exec_fixture::Root::new();
    let exec = fixture.exec();
    let (bounds, storage) = (exec.bounds(), exec.storage().budget());
    let identities =
        fsl_package_read::source_read::identity_rows(&emitted, admitted, bounds, storage)
            .expect("original identities");
    let equality =
        fsl_package_read::source_read::equality_witness(&emitted, admitted, bounds, storage)
            .expect("original equality");
    let bare = BarePackage::new(admitted)
        .with_supply(
            fsl_package_read::bare::BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            bounds,
            storage,
        )
        .expect("original package joins its witnesses");
    let node = nodes
        .iter()
        .find(|node| node.semantic_form.as_ref() == "refinement")
        .expect("one refinement");
    let view = fsl_package_read::analysis_view::AnalysisView::refinement(&bare, &node.node_id)
        .expect("the admitted refinement");
    let input = PackageModelInput::of_protocol_refinements_cancellable(
        &bare,
        &[view],
        &models,
        ModelNormalizationLimits::default(),
        bounds,
        storage,
    )
    .expect("both transitions are covered by their actual operation clauses");
    let world = bare.world(bounds, storage).expect("original model world");
    // Clause preparation accepts only keys that retain the package's admission.
    let mut preparation = fsl_package_read::input_preparation::InputPreparation::new(
        bounds,
        storage,
        filament_contract_model::NativeJoinLocus {
            source: filament_contract_model::NativeJoinLocusSource::Package,
            form: "transition-preparation-fixture",
        },
    );
    let graph = fsl_package_base::wire_id::WireGraph::try_of_admitted_package_native(
        admitted,
        &mut preparation,
    )
    .expect("original structural keys");
    assert!(bare
        .first_unread_protocol_refinement_form_bounded(
            &[view],
            Some((input.refinement_model(), &world, &graph)),
            bounds,
            storage,
            false,
        )
        .expect("both transition clauses project")
        .is_none());

    let interrupted = FixtureContext::new();
    interrupted
        .bounds()
        .cancel()
        .cancel(filament_exact::CancelCause::Requested);
    let Err(ImportedClauseFailure::Preparation(failure)) = bare
        .first_unread_protocol_refinement_form_bounded(
            &[view],
            None,
            interrupted.bounds(),
            interrupted.storage(),
            false,
        )
    else {
        panic!("pre-cancelled preparation may not visit a transition");
    };
    assert!(matches!(
        failure.stop(),
        Some(filament_exact::Stop::Cancelled {
            cause: filament_exact::CancelCause::Requested,
            ..
        })
    ));
}
