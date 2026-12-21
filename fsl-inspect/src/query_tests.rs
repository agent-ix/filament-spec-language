// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1068: the view query over typed subjects.

use core::num::NonZeroU64;

use filament_exact::{NodeKey, Origin, PathSegment};
use filament_semantic_value::catalog::CatalogCoded;
use fsl_foundation::{
    diagnostic::StageFailure,
    source::provenance::{RawSourceRef, SourceRegion},
};
use fsl_engine_kernel::model_check::graph::ReconstructionError;
use fsl_replay::test_support::{fixture_identifier, fixture_key, fixture_origin, FixtureContext};
use fsl_semantics::model::observation::DocumentRef;
use ix_trace_rs::trace;

use super::{
    query_view, QueryCause, QuerySubject, ViewDocument, ViewDocumentError, ViewQueryOptions,
    ViewRequestCause, ViewResult,
};
use crate::{
    tests::emitted_spine_package, InspectCause, InspectFailure, InspectLimits, NodeSelector,
    RenderCause, RenderForm, RenderSources,
};

fn options(bound: u64, form: RenderForm) -> ViewQueryOptions {
    ViewQueryOptions {
        bound: NonZeroU64::new(bound).expect("a positive bound"),
        form,
    }
}

type Failure = InspectFailure<QueryCause>;
type Plain<'a> = QuerySubject<'a, (), (), (), ()>;

fn node_key(package: &str, path: Vec<PathSegment>, ordinal: u64) -> NodeKey {
    let fixture = fsl_replay::test_support::prelude::FixtureContext::new();
    NodeKey::construct(
        package.to_owned(),
        path,
        ordinal,
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("fixture key is admitted")
}

fn node_key_text(key: &NodeKey) -> String {
    let fixture = fsl_replay::test_support::prelude::FixtureContext::new();
    fsl_foundation::node_wire::node_key_to_text(key, fixture.bounds(), fixture.storage())
        .expect("fixture key text is admitted")
        .as_str()
        .to_owned()
}

fn run<S, T, F, R>(
    subject: QuerySubject<'_, S, T, F, R>,
    bound: u64,
    limits: InspectLimits,
) -> Result<ViewResult, Failure>
where
    S: core::fmt::Debug,
    T: core::fmt::Debug + filament_canonical::Encode,
    F: core::fmt::Debug,
{
    let context = FixtureContext::new();
    query_view(
        subject,
        &options(bound, RenderForm::Json),
        &RenderSources::from_sources(Vec::new()),
        limits,
        fsl_replay::RenderLimits::default(),
        context.bounds().cancel(),
        context.bounds(),
        context.storage(),
    )
    .map(fsl_foundation::diagnostic::Staged::into_value)
}

fn unbounded<S, T, F, R>(subject: QuerySubject<'_, S, T, F, R>, bound: u64) -> ViewResult
where
    S: core::fmt::Debug,
    T: core::fmt::Debug + filament_canonical::Encode,
    F: core::fmt::Debug,
{
    run(subject, bound, InspectLimits::default()).expect("the query succeeds")
}

/// The bound at which `subject` first reports complete, found from the
/// frontier of a bound-1 query: the entries kept plus those left out.
fn total<S, T, F, R>(make: impl Fn() -> QuerySubject<'static, S, T, F, R>) -> u64
where
    S: core::fmt::Debug + 'static,
    T: core::fmt::Debug + filament_canonical::Encode + 'static,
    F: core::fmt::Debug + 'static,
    R: 'static,
{
    let first = unbounded(make(), 1);
    1 + first.omitted.len() as u64
}

/// For each kind: a bound at the total is complete, one below leaves exactly
/// one frontier entry, and the frontier is identity-named.
fn assert_frontier<S, T, F, R>(make: impl Fn() -> QuerySubject<'static, S, T, F, R>)
where
    S: core::fmt::Debug + 'static,
    T: core::fmt::Debug + filament_canonical::Encode + 'static,
    F: core::fmt::Debug + 'static,
    R: 'static,
{
    let total = total(&make);
    assert!(total >= 2, "the fixture has at least two entries");
    let complete = unbounded(make(), total);
    assert!(complete.complete && complete.omitted.is_empty());
    let one_short = unbounded(make(), total - 1);
    assert!(!one_short.complete);
    assert_eq!(one_short.omitted.len(), 1);
    let again = unbounded(make(), total - 1);
    let context = FixtureContext::new();
    assert_eq!(
        one_short
            .document(context.bounds(), context.storage())
            .expect("the frontier document projects within bounds"),
        again
            .document(context.bounds(), context.storage())
            .expect("the repeated frontier document projects within bounds")
    );
}

fn leaked_package() -> (
    &'static fsl_package::CheckedPackage,
    &'static fsl_package_base::Emission,
) {
    let (package, emission) = emitted_spine_package();
    (Box::leak(Box::new(package)), Box::leak(Box::new(emission)))
}

#[trace("FSpec-FR-304-AC-1", "FR-1068-AC-1")]
#[test]
fn equal_queries_give_equal_bytes_and_a_large_bound_is_complete() {
    let (package, emission) = leaked_package();
    let first = unbounded(Plain::Package { package, emission }, 10_000);
    let second = unbounded(Plain::Package { package, emission }, 10_000);
    assert!(first.complete && first.omitted.is_empty());
    let context = FixtureContext::new();
    let to_bytes = |result: &ViewResult| {
        result
            .to_bytes(context.bounds(), context.storage())
            .expect("the result projects within bounds")
            .expect("the result writes")
    };
    assert_eq!(to_bytes(&first), to_bytes(&second));
    assert_eq!(
        first
            .document(context.bounds(), context.storage())
            .expect("the result document projects within bounds")["format"],
        "view-result/1"
    );
}

#[trace("FSpec-FR-304-AC-6", "FR-1068-AC-2")]
#[test]
fn a_bound_one_below_the_total_leaves_exactly_one_frontier_entry() {
    let (package, emission) = leaked_package();
    assert_frontier(|| Plain::Package { package, emission });
    let node = package
        .checker_record()
        .semantic_graph()
        .nodes()
        .find(|node| node.declaration().is_some())
        .expect("a declared node")
        .key();
    assert_frontier(|| Plain::Node {
        package,
        emission,
        root: NodeSelector::Node(node.clone()),
    });
}

/// FR-297-AC-5: the public typed request uses the selected package's emitted
/// occurrence map for node and occurrence selectors and keeps both refusal
/// distinctions.
#[trace("TC-782", "FR-297-AC-5")]
#[test]
fn public_node_query_preserves_emitted_occurrences_and_selection_refusals() {
    use filament_semantic_value::provenance::OccurrenceKey;

    let (package, emission) = leaked_package();
    let graph = package.checker_record().semantic_graph();
    let source_map = fsl_package_base::Emission::source_map(emission);
    let selected = graph.nodes().find_map(|node| {
        let occurrences: Vec<_> = source_map
            .occurrences(&node.key())
            .map(|(key, regions)| (key.clone(), regions.to_vec()))
            .collect();
        (occurrences.len() >= 2).then_some((node.key(), occurrences))
    });
    let (node, expected) = selected.expect("the checked fixture has a multiply-occurring node");

    let all = unbounded(
        Plain::Node {
            package,
            emission,
            root: NodeSelector::Node(node.clone()),
        },
        10_000,
    );
    let actual = all.regions.get(&node).expect("the node has source regions");
    assert_eq!(actual.len(), expected.len());
    for (actual, (key, regions)) in actual.iter().zip(&expected) {
        assert_eq!(&actual.occurrence, key);
        assert_eq!(&actual.regions, regions);
    }

    let selected_occurrence = &expected[0].0;
    let one = unbounded(
        Plain::Node {
            package,
            emission,
            root: NodeSelector::Occurrence(selected_occurrence.clone()),
        },
        10_000,
    );
    let actual = one
        .regions
        .get(&node)
        .expect("the selected occurrence is mapped");
    assert_eq!(actual.len(), 1);
    assert_eq!(&actual[0].occurrence, selected_occurrence);
    assert_eq!(&actual[0].regions, &expected[0].1);

    let context = FixtureContext::new();
    let absent = [
        OccurrenceKey::new(node.clone(), fixture_origin("missing-role", 0)),
        OccurrenceKey::new(
            node.clone(),
            Origin::construct(
                selected_occurrence.origin().role().clone(),
                u64::MAX,
                context.bounds(),
                context.storage(),
            )
            .expect("the missing ordinal is admissible"),
        ),
    ];
    for occurrence in absent {
        assert!(matches!(
            run(
                Plain::Node {
                    package,
                    emission,
                    root: NodeSelector::Occurrence(occurrence),
                },
                10_000,
                InspectLimits::default(),
            ),
            Err(InspectFailure::Stage(StageFailure::Refused(
                QueryCause::Inspect(InspectCause::UnknownOccurrence { .. })
            )))
        ));
    }

    let foreign = fixture_key(
        "outside",
        vec![PathSegment::Text("not-in-package".to_owned())],
        0,
    );
    assert!(matches!(
        run(
            Plain::Node {
                package,
                emission,
                root: NodeSelector::Node(foreign),
            },
            10_000,
            InspectLimits::default(),
        ),
        Err(InspectFailure::Stage(StageFailure::Refused(
            QueryCause::Inspect(InspectCause::UnknownNode { .. })
        )))
    ));
}

#[trace("FSpec-FR-304-AC-2", "FR-1068-AC-5")]
#[test]
fn regions_and_the_frontier_name_nodes_of_the_package() {
    let (package, emission) = leaked_package();
    let graph = package.checker_record().semantic_graph();
    let result = unbounded(Plain::Package { package, emission }, 10_000);
    assert!(!result.regions.is_empty());
    for key in result.regions.keys() {
        assert!(graph.node(key.clone()).is_some(), "{key:?}");
    }
    let bounded = unbounded(Plain::Package { package, emission }, 1);
    let context = FixtureContext::new();
    let named: Vec<String> = graph
        .nodes()
        .map(|node| node_text(&node.key(), &context))
        .collect();
    for entry in &bounded.omitted {
        if let super::OmittedEntry::Named { kind: "node", name } = entry {
            assert!(named.contains(name), "{name}");
        }
    }
    assert!(bounded
        .omitted
        .iter()
        .any(|entry| matches!(entry, super::OmittedEntry::Named { kind: "node", .. })));
}

#[trace("FR-297-AC-10", "FR-1068-AC-3")]
#[test]
fn a_resource_limit_below_the_work_is_a_limit_not_an_incomplete_view() {
    let (package, emission) = leaked_package();
    let total = total(|| Plain::Package { package, emission });
    let limits = InspectLimits {
        max_view_entries: total - 1,
    };
    let result = run(Plain::Package { package, emission }, 10_000, limits);
    assert!(matches!(
        result,
        Err(InspectFailure::Stage(StageFailure::Limit(limit)))
            if limit.configured_bound() == total - 1 && limit.actual() == u128::from(total)
    ));
    let limits = InspectLimits {
        max_view_entries: total,
    };
    assert!(
        run(Plain::Package { package, emission }, 1, limits).is_ok_and(|result| !result.complete)
    );
}

#[trace("FSpec-FR-304-AC-5", "FSpec-FR-304-AC-3", "FR-1068-AC-4")]
#[test]
fn a_form_without_a_rendering_refuses_with_no_bytes() {
    let (package, emission) = leaked_package();
    let node = package
        .checker_record()
        .semantic_graph()
        .nodes()
        .next()
        .expect("a node")
        .key();
    for subject in [
        Plain::Package { package, emission },
        Plain::Node {
            package,
            emission,
            root: NodeSelector::Node(node),
        },
    ] {
        let view = subject.view_name();
        let context = FixtureContext::new();
        let result = query_view(
            subject,
            &options(10, RenderForm::Dot),
            &RenderSources::from_sources(Vec::new()),
            InspectLimits::default(),
            fsl_replay::RenderLimits::default(),
            context.bounds().cancel(),
            context.bounds(),
            context.storage(),
        );
        let Err(InspectFailure::Stage(StageFailure::Refused(QueryCause::Render(cause)))) = result
        else {
            panic!("dot refuses for {view}");
        };
        assert_eq!(cause, RenderCause::UnsupportedForm { view, form: "dot" });
        assert_eq!(cause.catalog_code().cause(), "unsupported-render-form");
    }
}

fn document(mutate: impl FnOnce(&mut serde_json::Value)) -> Vec<u8> {
    let mut value = serde_json::json!({
        "format": "view-request/1",
        "package": "fixture",
        "view": "package",
        "subject": "fixture",
        "traversal": null,
        "filter": null,
        "projection": null,
        "bound": 5,
        "renderer": {"form": "json", "profile": "filament.inspect-view/v1"},
    });
    mutate(&mut value);
    serde_json::to_vec(&value).expect("a request writes")
}

#[trace("FSpec-FR-304-AC-4", "FSpec-FR-304-AC-5", "FR-1068-AC-4")]
#[test]
fn a_request_document_is_admitted_or_refused_with_a_closed_cause() {
    ViewDocument::from_bytes(&document(|_| {})).expect("a complete request is admitted");
    let refused = |bytes: Vec<u8>| ViewDocument::from_bytes(&bytes).expect_err("refused");
    assert!(matches!(
        refused(document(|value| value["view"] = "widget".into())),
        ViewDocumentError::Invalid {
            cause: ViewRequestCause::UnknownViewKind,
            member: "/view",
            ..
        }
    ));
    for bound in [
        serde_json::json!(0),
        serde_json::json!("2"),
        serde_json::json!(-1),
    ] {
        assert!(matches!(
            refused(document(|value| value["bound"] = bound)),
            ViewDocumentError::Invalid {
                cause: ViewRequestCause::InvalidBound,
                member: "/bound",
                ..
            }
        ));
    }
    assert_eq!(
        refused(document(|value| value["filter"] = "odd".into())),
        ViewDocumentError::NonDefaultSelector { member: "/filter" }
    );
    for (member, value) in [
        ("/traversal", serde_json::json!(3)),
        ("/filter", serde_json::json!({})),
        ("/projection", serde_json::json!(["x"])),
    ] {
        let name = member.trim_start_matches('/').to_owned();
        assert_eq!(
            refused(document(|document| document[name.as_str()] = value)),
            ViewDocumentError::NonDefaultSelector { member }
        );
    }
    assert!(matches!(
        refused(document(|value| value["renderer"]["profile"] = "v9".into())),
        ViewDocumentError::Malformed { pointer, .. } if pointer == "/renderer/profile"
    ));
}

#[trace("FSpec-FR-304-AC-5", "FR-297-AC-9", "FR-1068-AC-4")]
#[test]
fn an_unknown_subject_and_a_result_kind_refuse_when_bound() {
    let (package, emission) = leaked_package();
    let context = FixtureContext::new();
    let bind = |bytes: Vec<u8>| {
        ViewDocument::from_bytes(&bytes)
            .expect("well formed")
            .bind(
                "fixture",
                package,
                emission,
                context.bounds(),
                context.storage(),
            )
            .map(|query| query.subject.view_name())
    };
    assert_eq!(
        bind(document(|_| {})).expect("the package query binds"),
        "package"
    );
    assert!(matches!(
        bind(document(|value| value["subject"] = "missing".into())),
        Err(InspectFailure::Stage(StageFailure::Refused(
            ViewDocumentError::Invalid {
                cause: ViewRequestCause::UnknownViewSubject,
                member: "/subject",
                ..
            }
        )))
    ));
    assert!(matches!(
        bind(document(|value| value["package"] = "other".into())),
        Err(InspectFailure::Stage(StageFailure::Refused(
            ViewDocumentError::Invalid {
                member: "/package",
                ..
            }
        )))
    ));
    let node = package
        .checker_record()
        .semantic_graph()
        .nodes()
        .find(|node| node.declaration().is_some())
        .expect("a declared node")
        .key();
    let key = node_text(&node, &context);
    assert_eq!(
        bind(document(|value| {
            value["view"] = "node".into();
            value["subject"] = key.clone().into();
        }))
        .expect("the node query binds"),
        "node"
    );
    for view in ["outcome", "counterexample", "trace", "state-graph"] {
        let refused = bind(document(|value| {
            value["view"] = view.into();
            value["subject"] = key.clone().into();
        }));
        assert!(matches!(
            refused,
            Err(InspectFailure::Stage(StageFailure::Refused(ViewDocumentError::Incompatible(
                InspectCause::IncompatibleSelection { selector }
            )))) if selector == view
        ));
    }
    assert!(matches!(
        bind(document(|value| {
            value["renderer"]["form"] = "dot".into();
        })),
        Err(InspectFailure::Stage(StageFailure::Refused(
            ViewDocumentError::Render(_)
        )))
    ));
}

fn node_text(node: &filament_exact::NodeKey, context: &FixtureContext) -> String {
    crate::node_selector_text(node, context.bounds(), context.storage())
        .expect("the node spells within fixture bounds")
}

fn snapshot(index: u8) -> DocumentRef {
    DocumentRef {
        authority: String::from("tests"),
        identity: format!("snapshot-{index}"),
    }
}

fn outcome_document() -> fsl_replay::OutcomeDocument {
    let source = RawSourceRef::new("tests", "source").unwrap();
    let diagnostics = (0..3)
        .map(|start| {
            fsl_replay::OutcomeDiagnostic::new(
                None,
                "invalid_runtime_input",
                Some(fsl_replay::OutcomeLocus::Region {
                    source: source.clone(),
                    start,
                    end: start + 5,
                }),
                "fixture",
            )
        })
        .collect();
    fsl_replay::OutcomeDocument::new(
        fsl_replay::Operation::Monitor,
        None,
        filament_semantic_value::catalog::Category::Refusal,
    )
    .with_diagnostics(diagnostics)
}

/// Each result kind: a bound at or above the total is complete, one below
/// leaves exactly one frontier entry (FSpec-FR-304-AC-6, FR-297-AC-7).
#[trace(
    "FSpec-FR-304-AC-4",
    "FSpec-FR-304-AC-6",
    "FR-297-AC-7",
    "FR-1068-AC-1",
    "FR-1068-AC-2"
)]
#[test]
fn outcome_counterexample_trace_and_graph_queries_report_their_frontier() {
    let document: &'static _ = Box::leak(Box::new(outcome_document()));
    assert_frontier(|| Plain::Outcome {
        document,
        occurrence_keys: &[None, None, None],
        emission: None,
    });

    let states: &'static [DocumentRef] =
        Box::leak(vec![snapshot(1), snapshot(2), snapshot(3)].into());
    assert_frontier(|| Plain::Trace {
        shape: fsl_eval::temporal::TemporalTrace::Lasso {
            prefix: 1,
            loop_len: 2,
        },
        states,
        deciding: Some(fsl_eval::temporal::TemporalPosition::new(2)),
    });
    let bounded = unbounded(
        Plain::Trace {
            shape: fsl_eval::temporal::TemporalTrace::Lasso {
                prefix: 1,
                loop_len: 2,
            },
            states,
            deciding: None,
        },
        2,
    );
    assert_eq!(
        bounded.omitted,
        [super::OmittedEntry::Named {
            kind: "position",
            name: "2".to_owned()
        }]
    );
    assert!(bounded.rendered.as_str().contains("loop_start"));

    let function: &'static _ = Box::leak(Box::new(
        fsl_replay::QualifiedName::new(vec![fixture_identifier("seven")]).unwrap(),
    ));
    let source = b"language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n\
        function seven using v(x: Int[0, 9], y: Int[0, 9]): Boolean pure { x < y }\n";
    let context = FixtureContext::new();
    let site: &'static _ = Box::leak(Box::new(
        fsl_replay::call_site(
            &fsl_cst::ParserContext::new(),
            fsl_foundation::SourceIdentity::new("tests", "inspect"),
            fsl_replay::CallSiteUnit::new(String::from("fixture"), "inspect.native", source),
            fsl_replay::CallSiteInputs {
                packages: &fsl_semantics::model::intake::ModelPackageInput::new(),
                dependencies: &fsl_replay::DependencyInput::default(),
                clocks: &fsl_replay::RequestClocks::default(),
            },
            function,
            &context.exec(),
        )
        .expect("the source locates seven")
        .site,
    ));
    let [(_, x), (_, y)] = site.parameters.as_slice() else {
        panic!("seven has two parameters");
    };
    let assignments: &'static [fsl_replay::CanonicalAssignment] = Box::leak(
        vec![
            fsl_replay::CanonicalAssignment {
                parameter: x.clone(),
                value: fsl_replay::WitnessValue::Integer(3),
            },
            fsl_replay::CanonicalAssignment {
                parameter: y.clone(),
                value: fsl_replay::WitnessValue::Integer(7),
            },
        ]
        .into(),
    );
    assert_frontier(|| Plain::Counterexample {
        function,
        site,
        assignments,
        certification: None,
    });
}

#[trace("FSpec-FR-304-AC-6", "FR-297-AC-7", "FR-1068-AC-2", "FR-1068-AC-5")]
#[test]
fn a_retained_state_graph_reports_its_frontier_and_no_graph_refuses() {
    let exploration: &'static _ = Box::leak(Box::new(explore_chain(3)));
    assert_frontier(|| QuerySubject::StateGraph(Some(exploration)));
    let result = run::<usize, String, usize, usize>(
        QuerySubject::StateGraph(None),
        5,
        InspectLimits::default(),
    );
    let Err(InspectFailure::Stage(StageFailure::Refused(QueryCause::Inspect(cause)))) = result
    else {
        panic!("no retained graph refuses");
    };
    assert_eq!(cause, InspectCause::UnavailableRetainedContent);
}

fn snapshot_region(source: &RawSourceRef) -> SourceRegion {
    SourceRegion::new(source.clone(), 1, 2).expect("a region")
}

#[trace("FSpec-FR-304-AC-4")]
#[test]
fn an_omitted_region_is_named_by_its_occurrence_and_bytes() {
    let source = RawSourceRef::new("tests", "source").unwrap();
    let entry = super::OmittedEntry::Region {
        occurrence: "occurrence".to_owned(),
        region: snapshot_region(&source),
    };
    let document = entry.document();
    assert_eq!(document["kind"], "region");
    assert_eq!(document["start"], 1);
    assert_eq!(document["end"], 2);
}

/// A chain `0 -> 1 -> ... -> n - 1`.
struct Chain(usize);

impl fsl_eval::simulation::TransitionSystem for Chain {
    type State = usize;
    type TransitionId = String;
    type Key = usize;
    type Finding = usize;
    type InitialError = std::convert::Infallible;

    fn initial_iter(
        &self,
    ) -> impl fsl_eval::simulation::InitialStream<Self::State, Self::InitialError> + '_ {
        fsl_eval::simulation::Plain(std::iter::once(Ok(0)))
    }
    fn key(&self, state: &usize) -> usize {
        *state
    }
    fn successors(
        &self,
        state: &usize,
        _ctx: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<
        fsl_eval::simulation::Expansion<String, usize, usize>,
        fsl_eval::simulation::ExpansionStop,
    > {
        let successors = if state + 1 < self.0 {
            vec![(String::from("step"), state + 1)]
        } else {
            Vec::new()
        };
        Ok(fsl_eval::simulation::Expansion {
            successors,
            findings: Vec::new(),
        })
    }
}

impl fsl_analyze::model_check::RetainedTransitionSystem for Chain {
    type Reconstruction = usize;

    fn reconstruction(
        &self,
        state: &usize,
        _ctx: &fsl_eval::context::EvalContext<'_>,
    ) -> Result<usize, ReconstructionError> {
        Ok(*state)
    }

    fn restore(
        &self,
        reconstruction: &usize,
        _ctx: &fsl_eval::context::EvalContext<'_>,
    ) -> Result<usize, fsl_analyze::model_check::StateRebuildError> {
        Ok(*reconstruction)
    }
}

fn explore_chain(
    states: usize,
) -> fsl_analyze::model_check::GraphExploration<usize, String, usize, usize> {
    let bounds = fsl_replay_spine::route::test_bounds();
    let mut ctx =
        fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    fsl_analyze::model_check::retain(
        &Chain(states),
        fsl_eval::simulation::ExplorationLimits::default(),
        filament_semantic_value::identity_limits::IdentityLimits::default(),
        None,
        || false,
        &mut ctx,
    )
    .expect("a chain has canonical identities")
}

fn dot_trace(bound: u64) -> String {
    let states: &'static [DocumentRef] =
        Box::leak(vec![snapshot(1), snapshot(2), snapshot(3)].into());
    let context = FixtureContext::new();
    let result = query_view(
        Plain::Trace {
            shape: fsl_eval::temporal::TemporalTrace::Lasso {
                prefix: 1,
                loop_len: 2,
            },
            states,
            deciding: None,
        },
        &options(bound, RenderForm::Dot),
        &RenderSources::from_sources(Vec::new()),
        InspectLimits::default(),
        fsl_replay::RenderLimits::default(),
        context.bounds().cancel(),
        context.bounds(),
        context.storage(),
    )
    .map(fsl_foundation::diagnostic::Staged::into_value)
    .expect("the dot query succeeds");
    result.rendered.as_str().to_owned()
}

/// A bounded trace in `dot` form draws the lasso back edge only when the
/// whole trace is kept; a truncated one invents no relationship.
#[trace("FSpec-FR-304-AC-3", "FR-1068-AC-2")]
#[test]
fn a_bounded_dot_trace_never_draws_an_edge_the_lasso_lacks() {
    let at = dot_trace(3);
    assert!(at.contains("n2 -> n1;"), "{at}");
    assert!(!at.contains("truncated"), "{at}");
    let inside = dot_trace(2);
    assert!(!inside.contains("n1 -> n1"), "{inside}");
    assert!(
        inside.contains("n0 -> n1;") && inside.contains("truncated"),
        "{inside}"
    );
    let below = dot_trace(1);
    assert!(!below.contains("-> n1"), "{below}");
    assert!(
        below.contains("n0 [") && below.contains("truncated"),
        "{below}"
    );
}
