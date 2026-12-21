// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-842 (FR-332): an infinite-trace temporal item settles only through
//! negotiation. The clause is real source over the ConfigVersion model; the
//! negotiation dispositions are the test's fixtures, as CG's `negotiate_*`
//! produces them outside this repository.

use filament_semantic_value::checking::CheckMode;
use std::collections::{BTreeMap, BTreeSet};

use filament_checked::model::capability::Capability;
use filament_semantic_value::catalog::{CatalogCoded, Category};
use filament_semantic_value::checking::CheckingLimits;
use fsl_foundation::bound::{DomainKind, FiniteBound};
use fsl_foundation::{BackendId, SourceIdentity};
use fsl_replay::{Execution, ResultLabel};
use fsl_route::request::{
    items_from_requirements, BoundRefusal, ExtentClassification, RequestWriter,
};
use fsl_route::{BackendDescriptor, Candidate, CandidateOutcome, Mode, ProviderOrigin, Registry};
use fsl_semantics::check::PackageDeclarations;
use fsl_semantics::check::SourceCheckedGraph;
use ix_trace_rs::trace;

/// ADR-018 §6's `Reaches`: `eventually holds(c.versionNumber = 2)` under the
/// infinite-trace profile.
fn reaches() -> SourceCheckedGraph {
    let document = crate::support::config_version_spine::spine::DOMAIN_PACKAGE.as_bytes();
    let packages = fsl_model_intake::package_input(
        [document],
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .unwrap();
    let text = String::from(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         profile t = \"filament.temporal.infinite-trace/v1\";\n\
         model Config = \"example/config-version\";\n\
         temporal Reaches using t over (c: Config::ConfigVersion) clock \"model-steps\" \
         on origin { eventually holds(c.versionNumber = 2) }\n",
    );
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        SourceIdentity::new("agent-ix", "test:negotiation"),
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

fn backend(id: &str, mode: Mode) -> BackendDescriptor {
    BackendDescriptor::new(
        Candidate::new(BackendId::new(id)),
        ProviderOrigin::Linked,
        fsl_route::ProviderParty::FirstParty,
        [(Capability::TemporalSatisfaction, mode)],
        // A bounded pair names the domains it can bound (FR-290).
        match mode {
            Mode::Bounded => Some(BTreeSet::from([DomainKind::Collection])),
            Mode::Unbounded => None,
        },
        None,
    )
    .expect("a well-formed descriptor")
}

fn registry_of(descriptors: impl IntoIterator<Item = BackendDescriptor>) -> Registry {
    let mut registry = Registry::new();
    for descriptor in descriptors {
        registry.register(descriptor).expect("one registration");
    }
    registry
}

/// The candidates the one `Reaches` item gets from `registry`.
fn candidates_of(graph: &SourceCheckedGraph, registry: &Registry) -> (Capability, Vec<Candidate>) {
    let items = items_from_requirements(graph.requirements(), registry, None);
    let [item] = items.as_slice() else {
        panic!("one temporal item: {items:#?}");
    };
    let CandidateOutcome::Candidates(set) = item.candidates() else {
        panic!("a computed candidate set");
    };
    (set.kind(), set.candidates().to_vec())
}

/// `Reaches` is written as one `unbounded` item with no finite bound
/// available, and a bounded request for it refuses and writes no item.
#[trace("TC-842", "FR-332-AC-1")]
#[test]
fn an_infinite_trace_item_is_unbounded_and_refuses_a_bounded_request() {
    let graph = reaches();
    let (occurrence, record) = graph
        .requirements()
        .iter()
        .next()
        .expect("the clause's requirement record");
    let requirements = record.requirements();
    let fixture = fsl_replay_base::test_support::FixtureContext::new();
    let copy_occurrence = || {
        let role = filament_exact::Role::construct(
            occurrence.origin().role().as_str().to_owned(),
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("the requirement role copies within fixture bounds");
        let origin = filament_exact::Origin::construct(
            role,
            occurrence.origin().ordinal(),
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("the requirement origin copies within fixture bounds");
        filament_semantic_value::provenance::OccurrenceKey::new(
            fsl_foundation::node_wire::node_key_from_view(
                occurrence.node().view(),
                fixture.bounds(),
                fixture.storage(),
            )
                .expect("the requirement occurrence copies within fixture bounds"),
            origin,
        )
    };
    assert_eq!(requirements.kind(), Capability::TemporalSatisfaction);

    let mut writer = RequestWriter::new();
    writer.item(copy_occurrence(), requirements);
    let [item] = writer.items() else {
        panic!("one item");
    };
    assert_eq!(item.kind(), Capability::TemporalSatisfaction);
    assert_eq!(
        item.extent(),
        ExtentClassification::Unbounded {
            finite_bound_available: false
        }
    );

    let fsl_semantics::family::ClaimExtent::Unbounded(domains) = requirements.extent() else {
        panic!("an unbounded extent");
    };
    let (formula, kind) = domains.iter().next().expect("the formula domain");
    assert_eq!(kind, DomainKind::InfiniteTrace);
    let before = writer.items().len();
    let refusal = writer
        .bounded_item(
            copy_occurrence(),
            requirements,
            BTreeMap::from([(formula.clone(), FiniteBound::cardinality(8))]),
            (fixture.bounds(), fixture.storage()),
        )
        .expect_err("no finite bound stands for an infinite-trace formula");
    assert!(
        matches!(refusal, BoundRefusal::UnboundableDomain { .. }),
        "{refusal:?}"
    );
    let code = refusal.catalog_code();
    assert_eq!(
        (code.code(), code.cause()),
        ("invalid_runtime_input", "invalid-value")
    );
    assert_eq!(
        writer.items().len(),
        before,
        "a refused request writes no item"
    );
}

/// The item's candidate set follows the registry: empty with none, the
/// bounded-only descriptor when only that is registered, the unbounded one
/// when only that is. This is the candidate computation only. The warned
/// `unsupported`/`unbounded-extent` settlements are CG's and no settlement
/// record exists in FSL, so FR-332-AC-2 is not tagged.
#[test]
fn an_infinite_trace_items_candidates_follow_the_registry() {
    let graph = reaches();

    let (kind, none) = candidates_of(&graph, &Registry::new());
    assert_eq!(
        fsl_semantics::check::capability_wire(kind),
        "temporal-satisfaction"
    );
    assert!(none.is_empty(), "{none:?}");

    let bounded = backend("bounded-only", Mode::Bounded);
    let modes: Vec<Mode> = bounded.advertises().map(|(_, mode)| mode).collect();
    assert_eq!(modes, [Mode::Bounded]);
    let (_, only) = candidates_of(&graph, &registry_of([bounded.clone()]));
    assert_eq!(only, [bounded.candidate().clone()]);

    let unbounded = backend("liveness", Mode::Unbounded);
    let (_, sole) = candidates_of(&graph, &registry_of([unbounded.clone()]));
    assert_eq!(sole, [unbounded.candidate().clone()]);
}

/// Each FR-360 label settles in its ADR-014 A-5 category; `failed` is
/// incomplete under `resource-incomplete` and an internal failure under any
/// other execution.
#[trace("TC-842", "FR-332-AC-3")]
#[test]
fn each_backend_result_label_maps_to_its_category() {
    let completed = Execution::Completed;
    assert_eq!(ResultLabel::Proved.category(completed), Category::Success);
    assert_eq!(
        ResultLabel::Refuted.category(completed),
        Category::Violation
    );
    assert_eq!(
        ResultLabel::Inconclusive.category(completed),
        Category::Inconclusive
    );
    assert_eq!(
        ResultLabel::Unsupported.category(completed),
        Category::Unsupported
    );
    assert_eq!(
        ResultLabel::Failed.category(Execution::ResourceIncomplete),
        Category::Incomplete
    );
    for other in [Execution::Completed, Execution::Failed] {
        assert_eq!(
            ResultLabel::Failed.category(other),
            Category::InternalFailure
        );
    }
}
