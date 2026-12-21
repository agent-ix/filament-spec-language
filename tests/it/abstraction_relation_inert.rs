// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-805 (FR-306-AC-3, FR-306-AC-4): carrying the abstraction relation in a
//! checked package changes no requirement record, no `route` result and no
//! clause disposition. Each case compiles FR-108's ConfigVersion unit twice,
//! once as written and once with a relation declaration after its last
//! declaration, so no span of an earlier declaration moves.

use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::checking::CheckingLimits;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::source::provenance::SourceRegion;
use fsl_foundation::{BackendId, SourceIdentity};
use fsl_package::{emit, export_bindings, CheckedPackage, ExportRefusal};
use fsl_replay::spine::{run_clause, ClauseRunStage};
use fsl_route::request::items_from_requirements;
use fsl_route::routing::{route, RouteDisposition};
use fsl_route::{
    descriptor_from_manifest, Candidate, CandidateOutcome, ManifestMembers, ProviderOrigin,
    Registry,
};
use fsl_semantics::check::capability_wire;
use fsl_semantics::check::PackageDeclarations;
use fsl_semantics::check::SourceCheckedGraph;
use ix_trace_rs::trace;

use crate::support::config_version_spine::{cases::CASES, spine};

/// FR-304-AC-1's relation over the ConfigVersion package: an object binding
/// with a field, the `config_history` population and `attemptUpdate`.
const RELATION: &str = "abstraction A using v {\n\
    type Config::ConfigVersion to \"store::Version\" { versionNumber to \"number\" means Int[0, 1000]; };\n\
    population Config::config_history to \"store::history\";\n\
    operation Config::ConfigVersion::attemptUpdate to \"store::update\" receiver \"self\" ();\n\
    }\n";

fn with_relation(unit: &str) -> String {
    format!("{unit}{RELATION}")
}

fn graph_of(text: &str) -> SourceCheckedGraph {
    let packages = fsl_model_intake::package_input(
        [spine::DOMAIN_PACKAGE.as_bytes()],
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .unwrap();
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        SourceIdentity::new("agent-ix", "test:abstraction-inert"),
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
    .unwrap_or_else(|refusals| panic!("{refusals:?}"))
}

/// One backend per capability the records need, each advertising its kind.
fn registry(graph: &SourceCheckedGraph) -> Registry {
    let mut registry = Registry::new();
    let mut kinds: Vec<&'static str> = graph
        .requirements()
        .values()
        .map(|record| capability_wire(record.requirements().kind()))
        .collect();
    kinds.sort_unstable();
    kinds.dedup();
    for kind in kinds {
        let descriptor = descriptor_from_manifest(
            Candidate::new(BackendId::new(format!("backend-{kind}"))),
            ProviderOrigin::Process,
            fsl_route::ProviderParty::ThirdParty,
            [(Some(kind), Some("unbounded"))],
            ManifestMembers {
                domains: None,
                fairness_kinds: None,
                evidence_kinds: None,
                memory_models: None,
                reductions: None,
            },
        )
        .expect("a valid manifest");
        registry.register(descriptor).expect("admitted");
    }
    registry
}

/// The `route` result of every requirement item of `graph` over `registry`:
/// an item with exactly one candidate settles `supported` with it, any other
/// item `unsupported`.
fn routes(graph: &SourceCheckedGraph, registry: &Registry) -> Vec<Option<Candidate>> {
    let items = items_from_requirements(graph.requirements(), registry, None);
    let dispositions: Vec<RouteDisposition> = items
        .iter()
        .map(|item| match item.candidates() {
            CandidateOutcome::Candidates(set) => match set.candidates() {
                [one] => RouteDisposition::Supported(one.clone()),
                _ => RouteDisposition::Unsupported,
            },
            _ => RouteDisposition::Unsupported,
        })
        .collect();
    route(&dispositions)
        .into_iter()
        .map(|target| target.cloned())
        .collect()
}

/// FR-306-AC-3: the ConfigVersion unit's requirement records are equal with
/// and without its relation declaration, and so are their `route` results
/// over the same backend descriptors.
#[trace("TC-805", "FR-306-AC-3")]
#[test]
fn a_relation_changes_no_requirement_record_or_route_result() {
    let without = graph_of(&spine::unit_text());
    let with = graph_of(&with_relation(&spine::unit_text()));
    assert!(without.abstraction().is_none());
    assert_eq!(
        with.abstraction().map(|relation| relation.len()),
        Some(3),
        "the declaration reaches the checked graph"
    );

    assert!(
        without.requirements().len() >= 3,
        "the unit's clauses write requirement records"
    );
    assert_eq!(with.requirements(), without.requirements());

    let registry = registry(&without);
    let route_without = routes(&without, &registry);
    assert_eq!(route_without.len(), without.requirements().len());
    assert!(
        route_without.iter().any(Option::is_some),
        "the registry routes at least one record"
    );
    assert_eq!(routes(&with, &registry), route_without);
}

/// FR-306-AC-4: every ConfigVersion corpus case of FR-108 run through
/// `run_clause` gives the same disposition for the unit with its relation
/// declaration as for the unit without it.
#[trace("TC-805", "FR-306-AC-4")]
#[test]
fn a_relation_changes_no_clause_disposition() {
    let directory = tempfile::tempdir().expect("a directory");
    let mut evaluated = 0;
    for &case in CASES {
        let path = directory.path().join(case.id());
        spine::write(&path, case).expect("the spine files");
        let plain = spine::request(&path, case).expect("a request");
        let mut carried = spine::request(&path, case).expect("a request");
        let fsl_replay::spine::ClauseRunSource::Program { bytes, .. } = &mut carried.source else {
            panic!("a program source");
        };
        let text = String::from_utf8(bytes.clone()).expect("UTF-8 source");
        *bytes = with_relation(&text).into_bytes();

        let plain = run_clause(plain).expect("a plain report");
        let carried = run_clause(carried).expect("a report with the relation");
        // A compile-stage refusal may name the source that contains the
        // declaration; its stage and category are
        // what must agree. Every other disposition is compared whole.
        if plain.disposition.stage() == ClauseRunStage::Compile {
            assert_eq!(carried.disposition.stage(), ClauseRunStage::Compile);
            assert_eq!(
                carried.disposition.category(),
                plain.disposition.category(),
                "{}",
                case.id()
            );
        } else {
            assert_eq!(
                format!("{:?}", carried.disposition),
                format!("{:?}", plain.disposition),
                "{}",
                case.id()
            );
            evaluated += 1;
        }
        assert_eq!(carried.disposition.truth(), plain.disposition.truth());
    }
    assert!(evaluated >= 10, "the corpus runs past compile: {evaluated}");
}

/// TC-804/TC-806: a relation authored in the unit survives checked-package
/// linking and emission, and per-item export refuses only the item whose
/// referenced population remains unbound.
#[trace("TC-804", "FR-306-AC-1", "FR-307-AC-1")]
#[test]
fn a_source_relation_is_emitted_and_unbound_items_name_the_population() {
    let base = graph_of(&spine::unit_text());
    let source_relation = "abstraction A using v {\n\
        type Config::ConfigVersion to \"store::Version\" { versionNumber to \"number\" means Int[0, 1000]; };\n\
        }\n";
    let text = format!(
        "{}function bump using v(c: Config::ConfigVersion): Integer pure {{ \
         deref(c).versionNumber + 1 }}\n{source_relation}",
        spine::unit_text()
    );
    let graph = graph_of(&text);

    let base_roots: Vec<_> = base.model_roots().collect();
    let relation_roots: Vec<_> = graph.model_roots().collect();
    assert_eq!(relation_roots, base_roots, "model admission is unchanged");
    assert_eq!(
        graph.abstraction().map(|relation| relation.len()),
        Some(1),
        "only ConfigVersion is bound"
    );

    let package = CheckedPackage::link(graph);
    assert_eq!(
        package.abstraction().map(|relation| relation.len()),
        Some(1),
        "linking carries the source-checked relation without copying it"
    );
    let source = package.checker_record().source().clone();
    let emission = emit(
        &package,
        &fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture()).regions(&move |_| {
            Some(SourceRegion::new(source.clone(), 0, 1).expect("a source region"))
        }),
    )
    .expect("the checked package emits");
    let wire: serde_json::Value =
        serde_json::from_slice(emission.package().bytes()).expect("the package is JSON");
    let nodes = wire["semantic_graph"]["nodes"]
        .as_array()
        .expect("semantic nodes");
    let relations: Vec<_> = nodes
        .iter()
        .filter(|node| node["semantic_form"] == "abstraction_relation")
        .collect();
    let [relation] = relations.as_slice() else {
        panic!("one emitted abstraction relation: {relations:?}");
    };
    assert_eq!(relation["body"]["term"], "abstraction_relation");
    assert_eq!(
        relation["body"]["objects"][0]["rust_type"],
        serde_json::json!(["store", "Version"])
    );

    let function_item = package
        .checker_record()
        .requirements()
        .iter()
        .find(|(_, record)| {
            record.requirements().kind()
                == filament_checked::model::capability::Capability::ValueValidity
        })
        .map(|(key, _)| key.clone())
        .expect("the unit has a value-validity item");
    let function_export = export_bindings(
        &package,
        std::slice::from_ref(&function_item),
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("function item export fits route bounds");
    let [Ok(bound)] = function_export.as_slice() else {
        panic!("the object-reading item is bound");
    };
    assert_eq!(bound.bindings.len(), 1);
    assert!(matches!(
        bound.bindings[0].0,
        fsl_semantics::check::AbstractionKey::Object(_)
    ));

    let clause = package
        .checked()
        .state_clause("ParentOrder")
        .expect("the population-ranging clause");
    let population_item = OccurrenceKey::new(clause.identity().clone(), clause.claim().clone());
    let population_export = export_bindings(
        &package,
        std::slice::from_ref(&population_item),
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("population item export fits route bounds");
    let [Err(ExportRefusal::Unbound { elements, .. })] = population_export.as_slice() else {
        panic!("the population-reading item refuses with its unbound element");
    };
    assert_eq!(elements.len(), 1);
    assert!(matches!(
        elements[0].key,
        fsl_semantics::check::AbstractionKey::Population(_)
    ));
    assert_eq!(elements[0].package, spine::PACKAGE_IDENTITY);
}
