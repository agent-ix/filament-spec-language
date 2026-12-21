// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-705 (FR-250-AC-1): a checked hybrid claim's requirement record gives
//! its request item the `hybrid-dynamics` requirement, which routes it to
//! the registered hybrid provider and never to EN-6.

use filament_semantic_value::checking::CheckMode;
use std::collections::BTreeSet;

use filament_checked::model::capability::Capability;
use filament_semantic_value::checking::CheckingLimits;
use fsl_foundation::bound::DomainKind;
use fsl_foundation::{BackendId, SourceIdentity};
use fsl_replay::{settle_hybrid_candidates, TerminalValue, UnavailabilityCause};
use fsl_route::request::items_from_requirements;
use fsl_route::{
    BackendDescriptor, Candidate, CandidateOutcome, DynamicsKind, Mode, ProviderOrigin, Registry,
    SolverBounds,
};
use fsl_semantics::check::PackageDeclarations;
use fsl_semantics::check::SourceCheckedGraph;
use ix_trace_rs::trace;

/// FR-447's `Braking` and `SlowEnough`, and `Reaches`, a temporal claim over
/// a model that is not hybrid. `{}` is the model's digest.
const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
     profile p = \"filament.temporal.infinite-trace/v1\";\n\
     model Config = \"example/config-version\";\n\
     hybrid Braking using p {\n\
       mode Moving invariant { v >= 0 and v <= 20 and a >= 1 and a <= 2 }\n\
         flow { v' = -a; a' = 0; t' = 1; }\n\
         transition to Stopped when { v = 0 } reset { v = 0 };\n\
       mode Stopped invariant { v = 0 }\n\
         flow { v' = 0; a' = 0; t' = 1; }\n\
     }\n\
     temporal SlowEnough using p over (h: Braking) clock \"model-time\" \
     on origin { always [0, 10] holds(h.v < 30) }\n\
     temporal Reaches using p over (c: Config::ConfigVersion) clock \"model-steps\" \
     on origin { eventually holds(c.versionNumber = 2) }\n";

fn graph() -> SourceCheckedGraph {
    let document = crate::support::config_version_spine::spine::DOMAIN_PACKAGE.as_bytes();
    let packages = fsl_model_intake::package_input(
        [document],
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .unwrap();
    let text = SOURCE.to_owned();
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        SourceIdentity::new("agent-ix", "test:hybrid"),
        "program.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let raw = parsed.source().reference().clone();
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let models = fsl_semantics::model::intake::admit_unit(
        &unit.selections().models,
        &packages,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("the model is admitted");
    PackageDeclarations::assemble(
        raw,
        "fixture".to_string(),
        unit,
        models,
        Vec::new(),
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("the unit assembles")
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &fsl_eval::value::S6aRewardEvaluator,
    )
    .expect("the unit checks")
}

fn discrete() -> BackendDescriptor {
    BackendDescriptor::new(
        Candidate::new(BackendId::new("fsl-model-check")),
        ProviderOrigin::Linked,
        fsl_route::ProviderParty::FirstParty,
        [(Capability::TemporalSatisfaction, Mode::Bounded)],
        Some(BTreeSet::from([DomainKind::Collection])),
        None,
    )
    .expect("a well-formed descriptor")
}

fn hybrid() -> BackendDescriptor {
    BackendDescriptor::new(
        Candidate::new(BackendId::new("hybrid-fixture")),
        ProviderOrigin::Linked,
        fsl_route::ProviderParty::FirstParty,
        [(Capability::TemporalSatisfaction, Mode::Bounded)],
        Some(BTreeSet::from([DomainKind::Collection])),
        None,
    )
    .expect("a well-formed descriptor")
    .with_dynamics(
        Some(BTreeSet::from([DynamicsKind::Hybrid])),
        Some(SolverBounds {
            max_solver_steps: Some(1_000_000),
            max_solver_time: Some(60),
        }),
    )
    .expect("the fixture publishes both solver bounds")
}

/// Each item's candidates, for the item labelled `hybrid-dynamics` and for
/// the one that is not, in request order.
fn routed(descriptors: impl IntoIterator<Item = BackendDescriptor>) -> Vec<(bool, Vec<String>)> {
    let mut registry = Registry::new();
    for descriptor in descriptors {
        registry.register(descriptor).expect("distinct identities");
    }
    let graph = graph();
    let items = items_from_requirements(graph.requirements(), &registry, None);
    assert_eq!(items.len(), 2, "one item for each temporal claim");
    let mut routed: Vec<(bool, Vec<String>)> = items
        .iter()
        .map(|item| {
            assert_eq!(item.kind(), Capability::TemporalSatisfaction);
            let CandidateOutcome::Candidates(set) = item.candidates() else {
                panic!("a computed candidate set");
            };
            (
                item.requirements() == ["hybrid-dynamics"],
                set.candidates()
                    .iter()
                    .map(|candidate| candidate.id().as_str().to_owned())
                    .collect(),
            )
        })
        .collect();
    routed.sort();
    routed
}

/// `SlowEnough`'s item carries `hybrid-dynamics` and routes to the hybrid
/// provider and not to EN-6 beside it, in either registration order, while
/// `Reaches`, over a model that is not hybrid, carries no label and routes to
/// EN-6 only. With no hybrid provider registered the hybrid item's candidate
/// set is empty and settles `unsupported`, `unsupported-requested-capability`.
#[trace("TC-705", "FR-250-AC-1")]
#[test]
fn a_checked_hybrid_claim_routes_to_the_hybrid_provider_only() {
    let both = vec![
        (false, vec!["fsl-model-check".to_owned()]),
        (true, vec!["hybrid-fixture".to_owned()]),
    ];
    for descriptors in [[discrete(), hybrid()], [hybrid(), discrete()]] {
        assert_eq!(routed(descriptors), both);
    }
    let alone = routed([discrete()]);
    assert_eq!(
        alone,
        vec![
            (false, vec!["fsl-model-check".to_owned()]),
            (true, Vec::new())
        ]
    );
    let label = |labelled: bool| -> &'static [&'static str] {
        if labelled {
            &["hybrid-dynamics"]
        } else {
            &[]
        }
    };
    let settled: Vec<_> = alone
        .iter()
        .map(|(labelled, candidates)| settle_hybrid_candidates(label(*labelled), candidates.len()))
        .collect();
    // Only the hybrid item is settled; `Reaches` has a candidate, and an
    // unlabelled item with none would still not be a hybrid item.
    assert_eq!(settled.len(), 2);
    assert!(settled[0].is_none());
    assert!(matches!(
        &settled[1],
        Some(TerminalValue::Unsupported(
            UnavailabilityCause::HybridProviderAbsent
        ))
    ));
    assert!(settle_hybrid_candidates(&[], 0).is_none());
    assert_eq!(
        UnavailabilityCause::HybridProviderAbsent.as_str(),
        "unsupported-requested-capability"
    );
    assert!(settle_hybrid_candidates(&["hybrid-dynamics"], 1).is_none());
}
