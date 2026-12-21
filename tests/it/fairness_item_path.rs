// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-134 (TC-535): a compiled package's clause fairness set reaches the
//! request item's candidate filter, against backends registered from
//! manifests.

use filament_checked::model::capability::Capability;
use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::checking::CheckingLimits;
use fsl_foundation::{BackendId, SourceIdentity};
use fsl_route::request::items_from_requirements;
use fsl_route::{
    descriptor_from_manifest, Candidate, CandidateOutcome, FairnessKindsMember, FairnessLabel,
    ManifestMembers, ProviderOrigin, Registry,
};
use fsl_semantics::check::PackageDeclarations;
use ix_trace_rs::trace;

/// The ConfigVersion unit with one infinite-trace clause whose body is `body`.
pub(crate) fn graph_of(body: &str) -> fsl_semantics::check::SourceCheckedGraph {
    let document = crate::support::config_version_spine::spine::DOMAIN_PACKAGE.as_bytes();
    let packages = fsl_model_intake::package_input(
        [document],
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .unwrap();
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         profile t = \"filament.temporal.infinite-trace/v1\";\n\
         model Config = \"example/config-version\";\n\
         temporal C using t over (c: Config::ConfigVersion) clock \"model-steps\" \
         on origin {{ {body} }}\n"
    );
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        SourceIdentity::new("agent-ix", "test:fairness"),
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
    .unwrap_or_else(|refusals| panic!("{body}: {refusals:?}"))
}

/// A registry of manifest-registered temporal backends: `both` advertises
/// `weak` and `strong`, `weak-only` advertises `weak`.
fn registry() -> Registry {
    let mut registry = Registry::new();
    for (id, labels) in [
        (
            "both",
            &[FairnessLabel::Text("weak"), FairnessLabel::Text("strong")][..],
        ),
        ("weak-only", &[FairnessLabel::Text("weak")][..]),
    ] {
        let descriptor = descriptor_from_manifest(
            Candidate::new(BackendId::new(id)),
            ProviderOrigin::Process,
            fsl_route::ProviderParty::ThirdParty,
            [(Some("temporal-satisfaction"), Some("unbounded"))],
            ManifestMembers {
                domains: None,
                fairness_kinds: Some(FairnessKindsMember::List(labels)),
                evidence_kinds: None,
                memory_models: None,
                reductions: None,
            },
        )
        .expect("a valid temporal manifest");
        registry.register(descriptor).expect("admitted");
    }
    registry
}

fn candidates_for(body: &str) -> Vec<String> {
    let graph = graph_of(body);
    let registry = registry();
    let items = items_from_requirements(graph.requirements(), &registry, None);
    let [item] = items.as_slice() else {
        panic!("one temporal item: {items:#?}");
    };
    assert_eq!(item.kind(), Capability::TemporalSatisfaction);
    let CandidateOutcome::Candidates(set) = item.candidates() else {
        panic!("a computed candidate set");
    };
    set.candidates()
        .iter()
        .map(|candidate| candidate.id().to_string())
        .collect()
}

const EVENTUALLY_TWO: &str = "always eventually holds(c.versionNumber = 2)";

/// FR-134-AC-1 through the compiled item path: a `strong` clause is given
/// only the backend whose manifest advertises `strong`; a `weak` clause is
/// given both; a clause with no fairness is given both.
#[trace("TC-535")]
#[test]
fn a_compiled_clauses_fairness_set_filters_its_items_candidates() {
    let fair =
        |kind: &str| format!("fair {kind} Config::ConfigVersion::attemptUpdate; {EVENTUALLY_TWO}");
    assert_eq!(candidates_for(&fair("strong")), ["both"]);
    assert_eq!(candidates_for(&fair("weak")), ["both", "weak-only"]);
    assert_eq!(candidates_for(EVENTUALLY_TWO), ["both", "weak-only"]);
}
