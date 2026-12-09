#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        inspect_node, inspect_package, inspect_state_graph, tests::emitted_spine_package,
        AssignmentView, InspectLimits, NodeSelector, OutcomeView, TracePositionView,
    };
    use filament_exact::CancelCause;
    use filament_semantic_value::catalog::Category;
    use fsl_foundation::{diagnostic::LimitKind, source::SourceIdentity, Span};
    use ix_trace_rs::trace;

    const EXPECTED_JSON: &[&str] = &[
        r#"refusal: {"format":"filament.inspect-view/v1","view":{"kind":"outcome","data":{"document":{"format":"filament-outcome/1","operation":"analyze","last_stage":null,"category":"refusal","items":[],"diagnostics":[{"cause":null,"code":"ill_typed","details":null,"locus":{"kind":"region","source":{"authority":"tests","identity":"ref-inv"},"start":4,"end":5},"message":"bad value"}],"artifacts":[],"result":null},"loci":[{"locus":{"kind":"region","source":{"authority":"tests","identity":"ref-inv"},"start":4,"end":5},"regions":[{"source_authority":"tests","source_identity":"ref-inv","start":4,"end":5}]}]}}}"#,
        r#"proved: {"format":"filament.inspect-view/v1","view":{"kind":"outcome","data":{"document":{"format":"filament-outcome/1","operation":"prove","last_stage":null,"category":"success","items":[{"request_index":0,"record":{"settled_by":"result"},"result":"proved","cause":null,"basis":{"type":"inductive","depth":0},"certification":"trusted","accounting":{"request_index":0,"settled_by":"result"},"category":"success"},{"request_index":1,"record":{"settled_by":"result"},"result":"proved","cause":null,"basis":{"type":"bounded-proof","checks":1},"certification":"certified","accounting":{"request_index":1,"settled_by":"result"},"category":"success"},{"request_index":2,"record":{"settled_by":"result"},"result":"proved","cause":null,"basis":{"type":"exhaustive"},"certification":"uncertified","accounting":{"request_index":2,"settled_by":"result"},"category":"success"},{"request_index":3,"record":{"settled_by":"result"},"result":"failed","cause":null,"accounting":{"request_index":3,"settled_by":"result"},"category":"internal-failure"}],"diagnostics":[],"artifacts":[],"result":null},"loci":[]}}}"#,
        r#"counterexample: {"format":"filament.inspect-view/v1","view":{"kind":"counterexample","data":{"function":"module.check","assignments":[{"parameter":"p","declaration_order":0,"identity":"fixture:[\"x\",]:0","value_text":"{\"type\":\"boolean\",\"value\":true}"}],"certification":"trusted"}}}"#,
        r#"lasso: {"format":"filament.inspect-view/v1","view":{"kind":"trace","data":{"shape":{"kind":"lasso","prefix":2,"loop_len":2},"positions":[{"position":0,"authority":"tests","identity":"s0"},{"position":1,"authority":"tests","identity":"s1"},{"position":2,"authority":"tests","identity":"s2"},{"position":3,"authority":"tests","identity":"s3"}],"loop_start":2,"deciding_position":1}}}"#,
        r#"graph: {"format":"filament.inspect-view/v1","view":{"kind":"state_graph","data":{"states":[{"index":0,"key_hex":"30","depth":0,"expanded":true,"findings":0},{"index":1,"key_hex":"31","depth":1,"expanded":true,"findings":0},{"index":2,"key_hex":"32","depth":2,"expanded":true,"findings":0}],"transitions":[{"source":0,"target":1,"transition_hex":"227374657022"},{"source":1,"target":2,"transition_hex":"227374657022"}],"completion":{"kind":"exhaustive","stats":{"states":3,"transitions":2,"depth":2},"horizon":null,"limit":null,"cause":null},"partial":false}}}"#,
    ];

    type V<'a> = View<'a, usize, String, usize>;
    type Doc = fsl_semantics::model::observation::DocumentRef;

    fn source_under(identity: &str, path: &str, text: &str) -> Source {
        Source::read_typed(
            SourceIdentity::new("tests", identity),
            path,
            text.as_bytes(),
            text.len(),
        )
        .unwrap_or_else(|_| panic!("fixture source is admitted"))
    }

    fn snapshot(identity: &str) -> Doc {
        Doc {
            authority: String::from("tests"),
            identity: String::from(identity),
        }
    }

    fn refusal_over(region: &SourceRegion, end: u64, message: &str) -> OutcomeDocument {
        OutcomeDocument::new(fsl_replay::Operation::Analyze, None, Category::Refusal)
            .with_diagnostics(vec![fsl_replay::OutcomeDiagnostic::new(
                None,
                "ill_typed",
                Some(fsl_replay::OutcomeLocus::Region {
                    source: region.source().clone(),
                    start: region.start(),
                    end,
                }),
                message,
            )])
    }

    fn text_of(document: &OutcomeDocument, sources: &RenderSources) -> String {
        render_outcome(
            document,
            RenderForm::Text,
            sources,
            RenderLimits::default(),
            &Cancel::new(),
        )
        .expect("diagnostic renders")
        .value()
        .as_str()
        .to_owned()
    }

    #[cfg(feature = "filament-extraction")]
    fn native_fence(
        document: &fsl_foundation::source::SourceIdentity,
        path: &str,
        clause: &str,
        first_line: usize,
        category: Category,
        diagnostics: Vec<fsl_replay::spine::NativeFenceDiagnostic>,
        actual: Option<usize>,
    ) -> fsl_replay::spine::NativeFenceResult {
        fsl_replay::spine::NativeFenceResult {
            document: document.clone(),
            path: path.to_owned(),
            clause: Some(clause.to_owned()),
            body: fsl_foundation::source::SourceIdentity::new("docs", format!("{path}#{clause}")),
            first_line,
            category,
            diagnostics,
            actual,
        }
    }

    #[cfg(feature = "filament-extraction")]
    fn native_fence_document(fences: Vec<fsl_replay::spine::NativeFenceResult>) -> OutcomeDocument {
        OutcomeDocument::from_native_fences(&fsl_replay::spine::NativeFenceReport { fences })
    }

    #[cfg(feature = "filament-extraction")]
    fn broken_fence() -> fsl_replay::spine::NativeFenceResult {
        use fsl_foundation::source::{SourceIdentity, SourceLabel};
        use fsl_replay::spine::{NativeFenceDiagnostic, NativeFenceUnit};

        let document = SourceIdentity::new("docs", "spec.md");
        let body = SourceIdentity::new("docs", "spec.md#Broken");
        let unit = NativeFenceUnit {
            document: document.clone(),
            path: String::from("spec.md"),
            clause: Some(String::from("Broken")),
            body: body.clone(),
        };
        let diagnostic = NativeFenceDiagnostic {
            unit,
            diagnostic: fsl_replay::OutcomeDiagnostic::new(
                Some("type-mismatch"),
                "ill_typed",
                Some(fsl_replay::OutcomeLocus::Region {
                    source: fsl_foundation::source::provenance::RawSourceRef::new(
                        "docs",
                        "spec.md#Broken",
                    )
                    .expect("valid test source identity"),
                    start: 0,
                    end: 1,
                }),
                "payload has the wrong type",
            )
            .with_source_label(Some(SourceLabel::Identity)),
            original_regions: vec![fsl_replay::OutcomeLocus::Located {
                file: String::from("spec.md"),
                span: fsl_foundation::LocatedSpan {
                    start: fsl_foundation::Position {
                        byte: 64,
                        line: 7,
                        column: 9,
                    },
                    end: fsl_foundation::Position {
                        byte: 65,
                        line: 7,
                        column: 10,
                    },
                },
            }],
        };
        native_fence(
            &document,
            "spec.md",
            "Broken",
            12,
            Category::Refusal,
            vec![diagnostic],
            None,
        )
    }

    fn render_default<S, T, F>(view: &View<'_, S, T, F>, form: RenderForm) -> Rendered
    where
        S: fmt::Debug,
        T: fmt::Debug + filament_canonical::Encode,
        F: fmt::Debug,
    {
        render_view(
            view,
            form,
            &RenderSources::from_sources([]),
            RenderLimits::default(),
            &Cancel::new(),
        )
        .expect("view renders")
        .into_value()
    }

    fn trace_view<'a>(
        states: &'a [Doc],
        shape: fsl_eval::temporal::TemporalTrace,
        loop_start: Option<usize>,
        deciding_position: Option<usize>,
    ) -> V<'a> {
        View::Trace(TraceView {
            shape,
            positions: states
                .iter()
                .enumerate()
                .map(|(position, state)| TracePositionView { position, state })
                .collect(),
            loop_start,
            deciding_position,
        })
    }

    fn lasso(states: &[Doc]) -> V<'_> {
        trace_view(
            states,
            fsl_eval::temporal::TemporalTrace::Lasso {
                prefix: 2,
                loop_len: 2,
            },
            Some(2),
            Some(1),
        )
    }

    fn four_states() -> [Doc; 4] {
        [
            snapshot("s0"),
            snapshot("s1"),
            snapshot("s2"),
            snapshot("s3"),
        ]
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
        ) -> impl Iterator<Item = Result<Self::State, Self::InitialError>> + '_ {
            std::iter::once(Ok(0))
        }
        fn key(&self, state: &usize) -> usize {
            *state
        }
        fn successors(
            &self,
            state: &usize,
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

        fn reconstruction(&self, state: &usize) -> Result<usize, filament_canonical::Error> {
            Ok(*state)
        }

        fn restore(
            &self,
            reconstruction: &usize,
        ) -> Result<usize, fsl_analyze::model_check::StateRebuildError> {
            Ok(*reconstruction)
        }
    }

    fn explore_chain(
        states: usize,
    ) -> fsl_analyze::model_check::GraphExploration<usize, String, usize, usize> {
        fsl_analyze::model_check::retain(
            &Chain(states),
            fsl_eval::simulation::ExplorationLimits::default(),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            None,
            || false,
        )
        .expect("a chain has canonical identities")
    }

    fn all_entries() -> InspectLimits {
        InspectLimits {
            max_view_entries: 1_000_000,
        }
    }

    fn graph_view(
        exploration: &fsl_analyze::model_check::GraphExploration<usize, String, usize, usize>,
    ) -> V<'_> {
        inspect_state_graph(Some(exploration), all_entries(), &Cancel::new())
            .expect("the retained graph is inspectable")
            .into_value()
    }

    fn proved_document() -> OutcomeDocument {
        use fsl_replay::{OutcomeItem, RequestIndex, TerminalRecord};
        let backend = || fsl_foundation::backend::BackendId::new("plugin");
        let item = |mut record: TerminalRecord| OutcomeItem::from_terminal(&mut record);
        OutcomeDocument::new(fsl_replay::Operation::Prove, None, Category::Success).with_items(
            vec![
                item(TerminalRecord::proved_by_provider(
                    RequestIndex::new(0),
                    backend(),
                    fsl_replay::Certification::Trusted,
                )),
                item(TerminalRecord::proved(RequestIndex::new(1), backend(), 1)),
                item(TerminalRecord::exhaustive(RequestIndex::new(2), backend())),
                item(TerminalRecord::failed(RequestIndex::new(3), backend())),
            ],
        )
    }

    #[trace("TC-783", "FR-298-AC-1", "FR-298-AC-6")]
    #[test]
    fn diagnostic_text_resolves_path_and_scalar_column_or_falls_back_to_the_reference() {
        let text_source = "a\r\néx\r\n";
        let input = source_under("ref-inv", "src/inv.fsl", text_source);
        let region = input
            .region(Span { start: 5, end: 6 })
            .expect("region starts after multibyte scalar");
        let document = refusal_over(&region, region.end(), "bad value");
        // CRLF advances one line, and the multibyte `é` occupies one scalar
        // column rather than two bytes.
        assert_eq!(
            text_of(&document, &RenderSources::from_sources([input.clone()])),
            "analyze: refusal (exit 20)\nsrc/inv.fsl:2:2: ill_typed: bad value\n"
        );

        let json = render_outcome(
            &document,
            RenderForm::Json,
            &RenderSources::from_sources([input.clone()]),
            RenderLimits::default(),
            &Cancel::new(),
        )
        .expect("JSON outcome renders");
        let json: serde_json::Value =
            serde_json::from_slice(json.value().bytes()).expect("outcome is JSON");
        assert_eq!(json["diagnostics"][0]["locus"]["start"], 5);
        assert_eq!(json["diagnostics"][0]["locus"]["end"], 6);
        assert!(json["diagnostics"][0]["locus"]["line"].is_null());
        assert!(json["diagnostics"][0]["locus"]["column"].is_null());

        let fallback_label = format!(
            "{}:{}-{}: ill_typed:",
            source_label(region.source()),
            region.start(),
            region.end()
        );
        let unrelated =
            RenderSources::from_sources([source_under("ref-other", "src/other.fsl", "zzz\n")]);
        for sources in [RenderSources::from_sources([]), unrelated] {
            let text = text_of(&document, &sources);
            assert!(text.contains(&fallback_label), "{text}");
            assert!(!text.contains("src/"), "{text}");
        }

        // The region's end exactly one byte past the source: unresolved.
        let past_end_by_one = u64::try_from(text_source.len()).unwrap() + 1;
        let past_end = refusal_over(&region, past_end_by_one, "bad range");
        let text = text_of(&past_end, &RenderSources::from_sources([input.clone()]));
        assert_eq!(
            text,
            format!(
                "analyze: refusal (exit 20)\n{}:{}-{past_end_by_one}: ill_typed: bad range\n",
                source_label(region.source()),
                region.start(),
            )
        );
        // The region's end exactly at the source's length still resolves.
        let at_end = refusal_over(&region, u64::try_from(text_source.len()).unwrap(), "edge");
        assert!(text_of(&at_end, &RenderSources::from_sources([input]))
            .contains("src/inv.fsl:2:2: ill_typed: edge"));
    }

    #[trace("TC-783", "FR-298-AC-11")]
    #[test]
    fn render_sources_hold_each_source_under_its_own_reference_and_keep_the_first() {
        let first = source_under("ref-a", "a.fsl", "alpha\n");
        let second = source_under("ref-b", "b.fsl", "beta\n");
        let region_a = first.region(Span { start: 0, end: 1 }).unwrap();
        let region_b = second.region(Span { start: 0, end: 1 }).unwrap();
        let sources = RenderSources::from_sources([first, second]);
        assert_eq!(
            text_of(&refusal_over(&region_a, 1, "m"), &sources),
            "analyze: refusal (exit 20)\na.fsl:1:1: ill_typed: m\n"
        );
        assert_eq!(
            text_of(&refusal_over(&region_b, 1, "m"), &sources),
            "analyze: refusal (exit 20)\nb.fsl:1:1: ill_typed: m\n"
        );

        let under_a = source_under("ref-same", "a.fsl", "same\n");
        let under_b = source_under("ref-same", "b.fsl", "same\n");
        let region = under_a.region(Span { start: 0, end: 1 }).unwrap();
        let sources = RenderSources::from_sources([under_a, under_b]);
        assert_eq!(
            text_of(&refusal_over(&region, 1, "m"), &sources),
            "analyze: refusal (exit 20)\na.fsl:1:1: ill_typed: m\n"
        );
    }

    #[trace("TC-783", "FR-298-AC-4")]
    #[test]
    fn outcome_json_is_the_existing_authoritative_document_bytes() {
        let document =
            OutcomeDocument::new(fsl_replay::Operation::Analyze, None, Category::Success);
        let rendered = render_outcome(
            &document,
            RenderForm::Json,
            &RenderSources::from_sources([]),
            RenderLimits::default(),
            &Cancel::new(),
        )
        .expect("outcome JSON renders");
        assert_eq!(
            rendered.value().bytes(),
            document.to_bytes().expect("document serializes")
        );
    }

    /// FR-298-AC-4 by variation: the same outcome rendered as text under two
    /// source sets reads differently (the path label changes), while its JSON
    /// is the same bytes both times and the document's own.
    #[trace("TC-783", "FR-298-AC-4")]
    #[test]
    fn outcome_json_does_not_change_when_the_text_rendering_does() {
        let under_a = source_under("ref-same", "a.fsl", "same\n");
        let under_b = source_under("ref-same", "b.fsl", "same\n");
        let region = under_a.region(Span { start: 0, end: 1 }).unwrap();
        let document = refusal_over(&region, 1, "m");
        let with_a = RenderSources::from_sources([under_a]);
        let with_b = RenderSources::from_sources([under_b]);
        assert_ne!(text_of(&document, &with_a), text_of(&document, &with_b));
        let json = |sources: &RenderSources| {
            render_outcome(
                &document,
                RenderForm::Json,
                sources,
                RenderLimits::default(),
                &Cancel::new(),
            )
            .expect("outcome JSON renders")
            .value()
            .bytes()
            .to_vec()
        };
        assert_eq!(json(&with_a), json(&with_b));
        assert_eq!(
            json(&with_a),
            document.to_bytes().expect("document serializes")
        );
    }

    /// The JSON of every AC-1 to AC-3 outcome and view is pinned to exact
    /// bytes. Text and DOT are rendered from the same values first, so a JSON
    /// that began to depend on either renderer (or on `Debug` text) would
    /// change these bytes.
    #[trace("TC-783", "FR-298-AC-4")]
    #[test]
    fn json_bytes_of_every_outcome_and_view_are_pinned_independent_of_text_and_dot() {
        let input = source_under("ref-inv", "src/inv.fsl", "a\néx\n");
        let region = input.region(Span { start: 4, end: 5 }).unwrap();
        let refusal = refusal_over(&region, region.end(), "bad value");
        let proved = proved_document();
        let function = fsl_replay::QualifiedName::new(vec![
            filament_exact::Identifier::new("module").unwrap(),
            filament_exact::Identifier::new("check").unwrap(),
        ])
        .unwrap();
        let node = filament_exact::NodeKey::new(
            "fixture",
            vec![filament_exact::PathSegment::Text(String::from("x"))],
            0,
        )
        .unwrap();
        let value = fsl_replay::WitnessValue::Boolean(true);
        let states = four_states();
        let exploration = explore_chain(3);
        let views: Vec<(&str, V<'_>)> = vec![
            (
                "refusal",
                View::Outcome(OutcomeView {
                    document: &refusal,
                    loci: vec![(
                        refusal.diagnostics()[0].locus().cloned(),
                        vec![region.clone()],
                    )],
                }),
            ),
            (
                "proved",
                View::Outcome(OutcomeView {
                    document: &proved,
                    loci: Vec::new(),
                }),
            ),
            (
                "counterexample",
                View::Counterexample(CounterexampleView {
                    function: &function,
                    assignments: vec![AssignmentView {
                        parameter: "p",
                        declaration_order: 0,
                        identity: &node,
                        value: &value,
                    }],
                    certification: Some(fsl_replay::Certification::Trusted),
                }),
            ),
            ("lasso", lasso(&states)),
            ("graph", graph_view(&exploration)),
        ];
        let mut json = Vec::new();
        for (name, view) in &views {
            let before = render_default(view, RenderForm::Json);
            // Render the display forms between the two JSON renders.
            let text = render_default(view, RenderForm::Text);
            assert!(!text.as_str().is_empty());
            if *name == "counterexample" {
                assert!(text
                    .as_str()
                    .starts_with("Counterexample for module.check\n"));
            }
            if matches!(view, View::Trace(_) | View::StateGraph(_)) {
                assert!(!render_default(view, RenderForm::Dot).as_str().is_empty());
            }
            let after = render_default(view, RenderForm::Json);
            assert_eq!(before, after, "{name}");
            json.push(format!("{name}: {}", before.as_str()));
        }
        let expected = EXPECTED_JSON;
        assert_eq!(json.len(), expected.len());
        for (actual, expected) in json.iter().zip(expected) {
            assert_eq!(actual, expected);
        }
    }

    #[trace("TC-783", "FR-298-AC-2", "FR-298-AC-4")]
    #[test]
    fn certification_reads_the_same_in_json_and_text() {
        let function =
            fsl_replay::QualifiedName::new(vec![filament_exact::Identifier::new("check").unwrap()])
                .unwrap();
        let view: V<'_> = View::Counterexample(CounterexampleView {
            function: &function,
            assignments: Vec::new(),
            certification: Some(fsl_replay::Certification::Uncertified),
        });
        assert!(render_default(&view, RenderForm::Json)
            .as_str()
            .contains(r#""certification":"uncertified""#));
        assert!(render_default(&view, RenderForm::Text)
            .as_str()
            .contains("Certification: uncertified\n"));
    }

    #[trace("TC-783", "FR-298-AC-3", "FR-298-AC-5")]
    #[test]
    fn dot_refuses_package_node_outcome_and_counterexample_views_but_text_and_json_render() {
        let (package, emission) = emitted_spine_package();
        let package_view = inspect_package(
            &package,
            &emission,
            InspectLimits::default(),
            &Cancel::new(),
        )
        .expect("the package is inspectable")
        .into_value();
        let seven = package
            .graph()
            .semantic_graph()
            .nodes()
            .find(|node| {
                node.declaration()
                    .is_some_and(|name| name.last().is_some_and(|part| part.as_str() == "seven"))
            })
            .expect("fixture declares seven")
            .key();
        let node_view = inspect_node(
            &package,
            &emission,
            &NodeSelector::Node(seven),
            InspectLimits::default(),
            &Cancel::new(),
        )
        .expect("the node is inspectable")
        .into_value();
        let document =
            OutcomeDocument::new(fsl_replay::Operation::Analyze, None, Category::Success);
        let function =
            fsl_replay::QualifiedName::new(vec![filament_exact::Identifier::new("check").unwrap()])
                .unwrap();
        let outcome_view: View<'_> = View::Outcome(OutcomeView {
            document: &document,
            loci: Vec::new(),
        });
        let counterexample_view: View<'_> = View::Counterexample(CounterexampleView {
            function: &function,
            assignments: Vec::new(),
            certification: None,
        });
        for (view, kind) in [
            (&package_view, "package"),
            (&node_view, "node"),
            (&outcome_view, "outcome"),
            (&counterexample_view, "counterexample"),
        ] {
            let result = render_view(
                view,
                RenderForm::Dot,
                &RenderSources::from_sources([]),
                RenderLimits::default(),
                &Cancel::new(),
            );
            let Err(failure) = result else {
                panic!("DOT for {kind} is refused with no bytes");
            };
            assert_eq!(failure.category(), Category::Refusal);
            assert_eq!(failure.category().exit_code(), 20);
            let StageFailure::Refused(cause) = failure else {
                panic!("DOT for {kind} is a typed refusal");
            };
            assert_eq!(
                cause,
                RenderCause::UnsupportedForm {
                    view: kind,
                    form: "dot",
                }
            );
            let code = cause.catalog_code();
            assert_eq!(
                code,
                CatalogCode::new("invalid_render_context", "unsupported-render-form")
            );
            let fields = cause.catalog_fields().expect("the cause carries payload");
            assert_eq!(fields["view"], kind);
            assert_eq!(fields["form"], "dot");
            for form in [RenderForm::Text, RenderForm::Json] {
                let rendered = render_view(
                    view,
                    form,
                    &RenderSources::from_sources([]),
                    RenderLimits::default(),
                    &Cancel::new(),
                )
                .expect("text and JSON are not refused");
                assert!(!rendered.value().as_str().is_empty());
            }
        }
        // The package JSON is explicit: a formatted `Debug` string appears nowhere.
        let json = render_default(&package_view, RenderForm::Json);
        let parsed: serde_json::Value = serde_json::from_str(json.as_str()).unwrap();
        assert_eq!(parsed["format"], VIEW_FORMAT);
        assert_eq!(parsed["view"]["kind"], "package");
        assert!(parsed["view"]["data"]["model_selections"].is_array());
        assert!(parsed["view"]["data"]["capability_report"].is_array());
        assert!(!json.as_str().contains("RequirementRecord"));
        assert!(!json.as_str().contains("OccurrenceKey"));
        let node_json = render_default(&node_view, RenderForm::Json);
        assert!(!node_json.as_str().contains("OccurrenceKey"));
        assert!(!node_json.as_str().contains("Application"));
    }

    #[trace("TC-783", "FR-298-AC-3", "FR-298-AC-10")]
    #[test]
    fn state_graph_dot_has_one_node_per_state_and_one_edge_per_transition() {
        let exploration = explore_chain(4);
        let view = graph_view(&exploration);
        let first = render_default(&view, RenderForm::Dot);
        let text = first.as_str();
        assert_eq!(text.matches(" -> ").count(), 3);
        assert_eq!(
            text.matches(" [label=").count() - text.matches(" -> ").count(),
            4
        );
        assert!(text.contains("n0 -> n1") && text.contains("n2 -> n3"));
        assert_eq!(first, render_default(&view, RenderForm::Dot));
    }

    #[trace("TC-783", "FR-298-AC-7", "FR-298-AC-10")]
    #[test]
    fn trace_dot_has_exact_lasso_edges_and_marks_the_deciding_position() {
        let states = four_states();
        let output = render_default(&lasso(&states), RenderForm::Dot);
        let text = output.as_str();
        assert_eq!(text.matches(" [label=").count(), 4);
        assert_eq!(text.matches(" -> ").count(), 4);
        for edge in ["n0 -> n1;", "n1 -> n2;", "n2 -> n3;", "n3 -> n2;"] {
            assert!(text.contains(edge), "{text}");
        }
        assert!(text.contains("n1 [label=\"1:") && text.contains("shape=doublecircle"));
        assert_eq!(text.matches("doublecircle").count(), 1);
        assert_eq!(output, render_default(&lasso(&states), RenderForm::Dot));

        let finite = trace_view(
            &states[..3],
            fsl_eval::temporal::TemporalTrace::Finite { len: 3 },
            None,
            None,
        );
        let output = render_default(&finite, RenderForm::Dot);
        assert_eq!(output.as_str().matches(" -> ").count(), 2);
        assert!(!output.as_str().contains("n2 ->"));
    }

    #[trace("TC-783", "FR-298-AC-2", "FR-298-AC-10")]
    #[test]
    fn trace_text_marks_loop_and_deciding_positions_in_order() {
        let states = [snapshot("s0"), snapshot("s1"), snapshot("s2")];
        let view = trace_view(
            &states,
            fsl_eval::temporal::TemporalTrace::Lasso {
                prefix: 1,
                loop_len: 2,
            },
            Some(1),
            Some(2),
        );
        let rendered = render_default(&view, RenderForm::Text);
        let lines: Vec<&str> = rendered.as_str().lines().collect();
        assert_eq!(lines.len(), 3);
        assert!(lines[0].starts_with("0: ") && !lines[0].contains('['));
        assert!(lines[1].starts_with("1: ") && lines[1].contains("[loop start]"));
        assert!(lines[2].starts_with("2: ") && lines[2].contains("[deciding]"));
        assert_eq!(rendered, render_default(&view, RenderForm::Text));
    }

    #[trace("TC-783", "FR-298-AC-2", "FR-298-AC-10")]
    #[test]
    fn counterexample_text_uses_parameter_declaration_order_and_bounds_bulk_values() {
        let function = fsl_replay::QualifiedName::new(vec![
            filament_exact::Identifier::new("module").unwrap(),
            filament_exact::Identifier::new("check").unwrap(),
        ])
        .unwrap();
        let node = |name: &str| {
            filament_exact::NodeKey::new(
                "fixture",
                vec![filament_exact::PathSegment::Text(String::from(name))],
                0,
            )
            .expect("fixture node is admissible")
        };
        let (first, second) = (node("first"), node("second"));
        let big = fsl_replay::WitnessValue::Text("x".repeat(1_048_576));
        let small = fsl_replay::WitnessValue::Boolean(true);
        // Supplied in reverse of declaration order.
        let view: V<'_> = View::Counterexample(CounterexampleView {
            function: &function,
            assignments: vec![
                AssignmentView {
                    parameter: "second",
                    declaration_order: 1,
                    identity: &second,
                    value: &small,
                },
                AssignmentView {
                    parameter: "first",
                    declaration_order: 0,
                    identity: &first,
                    value: &big,
                },
            ],
            certification: Some(fsl_replay::Certification::Trusted),
        });
        let rendered = render_default(&view, RenderForm::Text);
        let text = rendered.as_str();
        assert!(text.find("first | [value: ").unwrap() < text.find("second | ").unwrap());
        assert!(text.contains("Certification: trusted"));
        assert!(text.len() < 1_024);
        assert_eq!(rendered, render_default(&view, RenderForm::Text));
    }

    fn two_node_model_check_graph() -> (
        Vec<fsl_analyze::model_check::GraphNode>,
        std::collections::BTreeMap<fsl_analyze::model_check::NodeIndex, fsl_replay::OpenCause>,
        fsl_replay::RunEnd,
    ) {
        let node = |key: &[u8], depth| fsl_analyze::model_check::GraphNode {
            key: Some(fsl_eval::simulation::StateKey::from_canonical_bytes(
                key.to_vec(),
            )),
            identity: None,
            depth,
            labels: Vec::new(),
        };
        (
            vec![node(b"{\"a\":1}", 0), node(b"{\"a\":2}", 1)],
            std::collections::BTreeMap::new(),
            fsl_replay::RunEnd::Stopped {
                cause: fsl_replay::IncompleteCause::ResourceExhausted,
                limit: Some(fsl_replay::ReachedLimit {
                    limit: fsl_replay::ModelCheckLimit::MaxStates,
                    value: 2,
                }),
            },
        )
    }

    // A `NodeIndex` is only minted by the explorer, so these graphs carry
    // nodes and a stopped end but no edges or open frontier.
    #[trace("TC-783", "FR-298-AC-3", "FR-298-AC-10")]
    #[test]
    fn model_check_graph_json_and_dot_list_each_retained_node() {
        let (nodes, open, end) = two_node_model_check_graph();
        let view: V<'_> = View::ModelCheckStateGraph(ModelCheckStateGraphView {
            states: nodes.iter().collect(),
            transitions: Vec::new(),
            transition_identities: &[],
            open: &open,
            end: &end,
            partial: true,
        });
        let json = render_default(&view, RenderForm::Json);
        let parsed: serde_json::Value = serde_json::from_str(json.as_str()).unwrap();
        assert_eq!(parsed["view"]["kind"], "model_check_state_graph");
        let data = &parsed["view"]["data"];
        assert_eq!(data["nodes"].as_array().unwrap().len(), 2);
        assert_eq!(data["nodes"][1]["index"], 1);
        assert_eq!(data["nodes"][1]["depth"], 1);
        assert_eq!(data["nodes"][0]["key_hex"], hex_bytes(b"{\"a\":1}"));
        assert!(data["nodes"][0].get("identity_hex").is_none());
        assert_eq!(data["edges"].as_array().unwrap().len(), 0);
        assert_eq!(data["end"]["kind"], "stopped");
        assert_eq!(data["end"]["limit"]["value"], 2);
        assert_eq!(data["partial"], true);
        assert_eq!(json, render_default(&view, RenderForm::Json));

        let dot = render_default(&view, RenderForm::Dot);
        let text = dot.as_str();
        assert!(text.starts_with("digraph view {\n") && text.ends_with("}\n"));
        assert_eq!(text.matches(" [label=").count(), 2);
        assert!(text.contains("  n0 [label=") && text.contains("  n1 [label="));
        assert!(!text.contains(" -> "));
        assert_eq!(dot, render_default(&view, RenderForm::Dot));
    }

    #[trace("FR-126-AC-32", "TC-3244")]
    #[test]
    fn model_check_graph_fingerprint_json_labels_identity_without_a_canonical_key() {
        let (mut nodes, open, end) = two_node_model_check_graph();
        nodes[0].key = None;
        nodes[0].identity = Some(vec![0x01, 0xab]);
        let view: V<'_> = View::ModelCheckStateGraph(ModelCheckStateGraphView {
            states: nodes.iter().collect(),
            transitions: Vec::new(),
            transition_identities: &[],
            open: &open,
            end: &end,
            partial: true,
        });
        let json = render_default(&view, RenderForm::Json);
        let parsed: serde_json::Value = serde_json::from_str(json.as_str()).unwrap();
        let node = &parsed["view"]["data"]["nodes"][0];
        assert!(node.get("key_hex").is_none());
        assert_eq!(node["identity_hex"], "01ab");
    }

    #[trace("TC-783", "FR-298-AC-1", "FR-298-AC-6")]
    #[test]
    fn outcome_view_text_takes_its_region_from_the_aligned_locus_entry() {
        let input = source_under("ref-inv", "src/inv.fsl", "ab\ncd\n");
        let region = input.region(Span { start: 4, end: 5 }).unwrap();
        // The diagnostic's own locus is an occurrence; only the locus entry
        // carries the resolved region.
        let locus = fsl_replay::OutcomeLocus::Occurrence {
            occurrence: String::from("occ"),
        };
        let document =
            OutcomeDocument::new(fsl_replay::Operation::Analyze, None, Category::Refusal)
                .with_diagnostics(vec![fsl_replay::OutcomeDiagnostic::new(
                    None,
                    "ill_typed",
                    Some(locus.clone()),
                    "bad",
                )]);
        let sources = RenderSources::from_sources([input]);
        let aligned: V<'_> = View::Outcome(OutcomeView {
            document: &document,
            loci: vec![(Some(locus.clone()), vec![region])],
        });
        let rendered = render_view(
            &aligned,
            RenderForm::Text,
            &sources,
            RenderLimits::default(),
            &Cancel::new(),
        )
        .expect("an aligned outcome view renders");
        assert_eq!(
            rendered.value().as_str(),
            "analyze: refusal (exit 20)\nsrc/inv.fsl:2:2: ill_typed: bad\n"
        );

        let misaligned: V<'_> = View::Outcome(OutcomeView {
            document: &document,
            loci: Vec::new(),
        });
        let failure = render_view(
            &misaligned,
            RenderForm::Text,
            &sources,
            RenderLimits::default(),
            &Cancel::new(),
        )
        .expect_err("loci that do not align with the diagnostics are a fault");
        assert!(matches!(failure, StageFailure::Fault(_)));
    }

    #[trace("TC-783", "FR-298-AC-2", "FR-290-AC-4")]
    #[test]
    fn proved_item_text_shows_its_certification_beside_the_verdict_even_with_diagnostics() {
        let text = text_of(&proved_document(), &RenderSources::from_sources([]));
        assert!(
            text.contains("item 0: proved (success) trusted\n"),
            "{text}"
        );
        assert!(
            text.contains("item 1: proved (success) certified\n"),
            "{text}"
        );
        assert!(
            text.contains("item 2: proved (success) uncertified\n"),
            "{text}"
        );
        assert!(
            text.contains("item 3: failed (internal-failure)\n"),
            "{text}"
        );

        let with_diagnostic =
            proved_document().with_diagnostics(vec![fsl_replay::OutcomeDiagnostic::new(
                None,
                "ill_typed",
                None,
                "bad",
            )]);
        let text = text_of(&with_diagnostic, &RenderSources::from_sources([]));
        assert!(
            text.starts_with("prove: success (exit 0)\n<no-source>: ill_typed: bad\n"),
            "{text}"
        );
        assert!(
            text.contains("item 0: proved (success) trusted\n"),
            "{text}"
        );
    }

    #[trace("TC-783", "FR-298-AC-8")]
    #[test]
    fn output_bytes_bound_is_inclusive_and_refusal_returns_no_bytes_after_the_last_fitting_unit() {
        let states = four_states();
        let view = lasso(&states);
        let full = render_default(&view, RenderForm::Dot);
        let sources = RenderSources::from_sources([]);
        let exact = render_view(
            &view,
            RenderForm::Dot,
            &sources,
            RenderLimits {
                output_bytes: full.bytes().len(),
            },
            &Cancel::new(),
        )
        .expect("the exact bound admits every byte")
        .into_value();
        assert_eq!(exact, full);

        let total_units = full.as_str().lines().count();
        let mut charged = 0;
        let refusal = render_view_observed(
            &view,
            RenderForm::Dot,
            &sources,
            RenderLimits {
                output_bytes: full.bytes().len() - 1,
            },
            &Cancel::new(),
            &mut |charges| charged = charges,
        );
        let Err(failure) = refusal else {
            panic!("one byte short refuses with no bytes");
        };
        assert_eq!(failure.category(), Category::Incomplete);
        assert_eq!(failure.category().exit_code(), 22);
        let StageFailure::Limit(limit) = failure else {
            panic!("the refusal is a limit");
        };
        assert_eq!(limit.kind(), LimitKind::InputBytes);
        assert_eq!(
            limit.catalog_code(),
            CatalogCode::new("stage_limit_exceeded", "input-bytes-exceeded")
        );
        assert_eq!(limit.setting(), Setting::RenderOutputBytes);
        assert_eq!(limit.setting().name(), "render.output_bytes");
        assert_eq!(limit.configured_bound(), full.bytes().len() as u64 - 1);
        assert_eq!(limit.actual(), full.bytes().len() as u128);
        // Every unit but the refused last one was charged; none after it.
        assert_eq!(charged, total_units - 1);
    }

    #[trace("TC-783", "FR-298-AC-9")]
    #[test]
    fn cancelling_from_a_second_thread_stops_render_view_at_its_next_charge() {
        let exploration = explore_chain(100_000);
        let view = graph_view(&exploration);
        let cancel = Cancel::new();
        let (cancel_tx, cancel_rx) = std::sync::mpsc::channel::<()>();
        let (done_tx, done_rx) = std::sync::mpsc::channel::<()>();
        let mut observed = 0;
        let mut after_cancel = 0;
        let canceller = &cancel;
        let result = std::thread::scope(|scope| {
            scope.spawn(move || {
                cancel_rx
                    .recv()
                    .expect("the observer asks for cancellation");
                canceller.cancel(CancelCause::Deadline);
                done_tx.send(()).expect("the observer waits for it");
            });
            render_view_observed(
                &view,
                RenderForm::Dot,
                &RenderSources::from_sources([]),
                RenderLimits::default(),
                &cancel,
                &mut |charges| {
                    observed = charges;
                    if cancel.cause().is_some() {
                        after_cancel += 1;
                    }
                    if charges == 1_000 {
                        cancel_tx.send(()).expect("the canceller is waiting");
                        done_rx.recv().expect("the canceller finished");
                    }
                },
            )
        });
        let Err(failure) = result else {
            panic!("a cancelled render returns no bytes");
        };
        assert!(matches!(
            failure,
            StageFailure::Cancelled(CancelCause::Deadline)
        ));
        assert_eq!(failure.category().exit_code(), 22);
        assert_eq!(observed, 1_000);
        assert!(after_cancel <= 1);
    }

    #[trace("TC-783", "FR-298-AC-9")]
    #[test]
    fn a_handle_cancelled_before_render_returns_requested_before_the_first_charge() {
        let states = four_states();
        let exploration = explore_chain(3);
        let views = [lasso(&states), graph_view(&exploration)];
        for view in &views {
            for form in [RenderForm::Dot, RenderForm::Text, RenderForm::Json] {
                let cancel = Cancel::new();
                cancel.cancel(CancelCause::Requested);
                let mut charges = 0;
                let result = render_view_observed(
                    view,
                    form,
                    &RenderSources::from_sources([]),
                    RenderLimits::default(),
                    &cancel,
                    &mut |_| charges += 1,
                );
                assert!(matches!(
                    result,
                    Err(StageFailure::Cancelled(CancelCause::Requested))
                ));
                assert_eq!(charges, 0);
            }
        }
        let cancel = Cancel::new();
        cancel.cancel(CancelCause::Requested);
        let document =
            OutcomeDocument::new(fsl_replay::Operation::Analyze, None, Category::Success);
        for form in [RenderForm::Json, RenderForm::Text] {
            assert!(matches!(
                render_outcome(
                    &document,
                    form,
                    &RenderSources::from_sources([]),
                    RenderLimits::default(),
                    &cancel,
                ),
                Err(StageFailure::Cancelled(CancelCause::Requested))
            ));
        }
    }

    /// FR-865-AC-1 (TC-2455): the text of an outcome document opens with a
    /// header naming its operation, category, exit code and last stage, and
    /// each diagnostic with a cause is followed by its `cause` line.
    #[test]
    #[trace("TC-2455", "FR-865-AC-1")]
    fn text_outcome_names_operation_category_exit_stage_and_cause() {
        let refusal = OutcomeDocument::new(
            fsl_replay::Operation::Check,
            Some(fsl_replay::OutcomeStage::S3),
            Category::Refusal,
        )
        .with_diagnostics(vec![fsl_replay::OutcomeDiagnostic::new(
            Some("type-mismatch"),
            "ill_typed",
            None,
            "bad value",
        )]);
        let text = text_of(&refusal, &RenderSources::from_sources([]));
        let lines: Vec<&str> = text.lines().collect();
        assert_eq!(
            lines.first(),
            Some(&"check: refusal (exit 20) at stage checking"),
            "{text}"
        );
        let diagnostic = lines
            .iter()
            .position(|line| line.contains("ill_typed: bad value"))
            .unwrap_or_else(|| panic!("no diagnostic line: {text}"));
        assert_eq!(
            lines.get(diagnostic + 1),
            Some(&"  cause: type-mismatch"),
            "{text}"
        );

        let packaged = OutcomeDocument::new(
            fsl_replay::Operation::Package,
            Some(fsl_replay::OutcomeStage::S4),
            Category::Success,
        );
        assert_eq!(
            text_of(&packaged, &RenderSources::from_sources([])),
            "package: success (exit 0) at stage packaging\n"
        );
    }

    /// FR-865-AC-8 (TC-3114): a catalog hint follows cause and label lines,
    /// while a diagnostic without a hint has no hint line.
    #[test]
    #[trace("TC-3114", "FR-865-AC-8")]
    fn text_outcome_writes_catalog_hints_and_omits_absent_hints() {
        let hinted = OutcomeDocument::new(
            fsl_replay::Operation::Check,
            Some(fsl_replay::OutcomeStage::S3),
            Category::Refusal,
        )
        .with_diagnostics(vec![fsl_replay::OutcomeDiagnostic::new(
            Some("type-mismatch"),
            "ill_typed",
            None,
            "bad value",
        )]);
        let text = text_of(&hinted, &RenderSources::from_sources([]));
        let lines: Vec<&str> = text.lines().collect();
        assert!(lines.contains(&"  cause: type-mismatch"), "{text}");
        assert!(
            lines.contains(&"  hint: Give the expression a value of the required type."),
            "{text}"
        );
        let cause = lines
            .iter()
            .position(|line| *line == "  cause: type-mismatch")
            .expect("the cause is rendered");
        assert_eq!(
            lines.get(cause + 1),
            Some(&"  hint: Give the expression a value of the required type."),
            "{text}"
        );

        let unhinted = OutcomeDocument::new(fsl_replay::Operation::Check, None, Category::Refusal)
            .with_diagnostics(vec![fsl_replay::OutcomeDiagnostic::new(
                None,
                "invalid-request",
                None,
                "invalid request",
            )]);
        let text = text_of(&unhinted, &RenderSources::from_sources([]));
        assert!(
            !text.lines().any(|line| line.starts_with("  hint:")),
            "{text}"
        );
    }

    #[cfg(feature = "filament-extraction")]
    #[test]
    #[trace("TC-2455", "FR-865-AC-25")]
    fn text_outcome_renders_native_fence_items_and_diagnostics_in_report_order() {
        use fsl_foundation::source::SourceIdentity;
        use fsl_replay::spine::{NativeFenceDiagnostic, NativeFenceUnit};

        let document_id = SourceIdentity::new("docs", "spec.md");
        let broken = broken_fence();
        let repeated_body = SourceIdentity::new("docs", "spec.md#Repeated");
        let repeated = native_fence(
            &document_id,
            "spec.md",
            "Repeated",
            20,
            Category::Refusal,
            vec![NativeFenceDiagnostic {
                unit: NativeFenceUnit {
                    document: document_id.clone(),
                    path: String::from("spec.md"),
                    clause: Some(String::from("Repeated")),
                    body: repeated_body,
                },
                diagnostic: fsl_replay::OutcomeDiagnostic::new(
                    None,
                    "invalid-request",
                    None,
                    "the clause heading names multiple fences",
                ),
                original_regions: Vec::new(),
            }],
            Some(2),
        );
        let document = native_fence_document(vec![
            native_fence(
                &document_id,
                "spec.md",
                "Healthy",
                4,
                Category::Success,
                Vec::new(),
                None,
            ),
            broken,
            repeated,
        ]);

        let text = text_of(&document, &RenderSources::from_sources([]));
        assert_eq!(
            text,
            concat!(
                "check: refusal (exit 20) at stage packaging\n",
                "item 0: checked (success) clause Healthy first-line 4\n",
                "item 1: checked (refusal) clause Broken first-line 12\n",
                "spec.md:7:9: ill_typed: payload has the wrong type\n",
                "  cause: type-mismatch\n",
                "  label: identity\n",
                "  hint: Give the expression a value of the required type.\n",
                "item 2: checked (refusal) clause Repeated first-line 20\n",
                "  actual: 2\n",
                "<no-source>: invalid-request: the clause heading names multiple fences\n",
            )
        );
    }

    #[cfg(feature = "filament-extraction")]
    #[test]
    #[trace("TC-783", "FR-298-AC-12")]
    fn native_fence_text_output_limit_fails_on_the_final_hint_line() {
        let document = native_fence_document(vec![broken_fence()]);
        let sources = RenderSources::from_sources([]);
        let complete = render_outcome(
            &document,
            RenderForm::Text,
            &sources,
            RenderLimits::default(),
            &Cancel::new(),
        )
        .expect("the default output bound admits a fence result")
        .value()
        .as_str()
        .to_owned();
        assert!(
            complete.ends_with("  hint: Give the expression a value of the required type.\n"),
            "{complete}"
        );

        let byte_count = complete.len();
        let mut charged = 0;
        let failure = render_outcome_observed(
            &document,
            RenderForm::Text,
            &sources,
            RenderLimits {
                output_bytes: byte_count - 1,
            },
            &Cancel::new(),
            &mut |charges| charged = charges,
        )
        .expect_err("one byte below the complete output refuses without a partial result");
        assert_eq!(failure.category(), Category::Incomplete);
        assert_eq!(failure.category().exit_code(), 22);
        let StageFailure::Limit(limit) = failure else {
            panic!("the final hint line exceeds the render byte limit");
        };
        assert_eq!(limit.kind(), LimitKind::InputBytes);
        assert_eq!(limit.setting(), Setting::RenderOutputBytes);
        assert_eq!(limit.setting().name(), "render.output_bytes");
        assert_eq!(limit.configured_bound(), byte_count as u64 - 1);
        assert_eq!(limit.actual(), byte_count as u128);
        assert_eq!(charged, complete.lines().count() - 1);

        let exact = render_outcome(
            &document,
            RenderForm::Text,
            &sources,
            RenderLimits {
                output_bytes: byte_count,
            },
            &Cancel::new(),
        )
        .expect("the exact byte bound admits every line")
        .value()
        .as_str()
        .to_owned();
        assert_eq!(exact, complete);
    }

    #[test]
    #[trace("TC-2455", "FR-865-AC-2")]
    fn text_outcome_renders_monitor_item_category_clause_and_inner_cause() {
        let document = OutcomeDocument::settled(
            fsl_replay::Operation::Monitor,
            Some(fsl_replay::OutcomeStage::S6c),
            vec![fsl_replay::OutcomeItem::undefined_evaluation(
                fsl_foundation::RequestIndex::new(0),
                "position 1",
                "division-by-zero",
            )],
        );
        let text = text_of(&document, &RenderSources::from_sources([]));
        assert!(
            text.contains("monitor: violation (exit 10) at stage model-checking"),
            "{text}"
        );
        assert!(text.contains("item 0: refuted (violation)"), "{text}");
        assert!(
            text.contains("  cause: undefined-evaluation (division-by-zero)"),
            "{text}"
        );
    }

    /// Provenance: QSL-2871.
    #[test]
    #[trace("FR-865-AC-2")]
    fn text_witness_renders_shop_paid_short_operands_in_source_order() {
        use filament_semantic_value::provenance::OccurrenceKey;
        use fsl_foundation::source::provenance::PackageSourceMap;

        let text = "self.charged = 4000; self.total = 4200";
        let source = source_under("paid-short", "rules/paid-in-full.fsl", text);
        let region_for = |spelling: &str| {
            let start = text.find(spelling).expect("spelling is in fixture");
            source
                .region(Span {
                    start,
                    end: start + spelling.len(),
                })
                .expect("fixture span is valid")
        };
        let receiver = filament_exact::NodeKey::new(
            "paid-short",
            vec![filament_exact::PathSegment::Text("receiver".to_owned())],
            0,
        )
        .expect("receiver key is valid");
        let int_type = filament_exact::NodeKey::new(
            "paid-short",
            vec![filament_exact::PathSegment::Text("scalar_type".to_owned())],
            0,
        )
        .expect("type key is valid");
        let record_type = filament_exact::NodeKey::new(
            "paid-short",
            vec![filament_exact::PathSegment::Text(
                "composite_type".to_owned(),
            )],
            0,
        )
        .expect("record key is valid");
        let field = |name: &str| {
            filament_exact::NodeKey::new(
                "paid-short",
                vec![
                    filament_exact::PathSegment::Text("expression".to_owned()),
                    filament_exact::PathSegment::Text("query".to_owned()),
                    filament_exact::PathSegment::Node(receiver.clone()),
                    filament_exact::PathSegment::Text("filament.op.record.project".to_owned()),
                    filament_exact::PathSegment::Node(record_type.clone()),
                    filament_exact::PathSegment::Text(name.to_owned()),
                    filament_exact::PathSegment::Text("false".to_owned()),
                    filament_exact::PathSegment::Text("query".to_owned()),
                    filament_exact::PathSegment::Node(int_type.clone()),
                    filament_exact::PathSegment::Node(int_type.clone()),
                ],
                0,
            )
            .expect("field key is valid")
        };
        let charged = field("charged");
        let total = field("total");
        let comparison = filament_exact::NodeKey::new(
            "paid-short",
            vec![
                filament_exact::PathSegment::Text("expression".to_owned()),
                filament_exact::PathSegment::Text("binary".to_owned()),
                filament_exact::PathSegment::Node(charged.clone()),
                filament_exact::PathSegment::Node(total.clone()),
                filament_exact::PathSegment::Text("filament.op.integer.eq".to_owned()),
                filament_exact::PathSegment::Text("binary".to_owned()),
                filament_exact::PathSegment::Node(int_type.clone()),
            ],
            0,
        )
        .expect("comparison key is valid");
        let occurrence = |node| {
            OccurrenceKey::new(
                node,
                filament_exact::Origin::new(filament_exact::Role::new("expression"), 0),
            )
        };
        let source_map = PackageSourceMap::from_entries([
            (
                occurrence(charged.clone()),
                vec![region_for("self.charged")],
            ),
            (occurrence(total.clone()), vec![region_for("self.total")]),
            (occurrence(int_type.clone()), vec![region_for("self.total")]),
        ])
        .expect("fixture source map is valid");
        let sources = RenderSources {
            sources: vec![source.clone()],
            source_map: Some(Arc::new(source_map)),
        };
        let witness = serde_json::json!({
            "deciding_comparison": {
                "node_id": fsl_foundation::node_wire::node_key_to_text(&comparison)
                    .expect("comparison encodes"),
                "role": "expression",
                "ordinal": 0
            },
            "operands": [
                {"kind": "integer", "decimal": "4000"},
                {"kind": "integer", "decimal": "4200"}
            ]
        });

        assert_eq!(
            witness_line(&witness, &sources).as_deref(),
            Some("  witness: self.charged = 4000, self.total = 4200")
        );

        let literal_comparison = filament_exact::NodeKey::new(
            "paid-short",
            vec![
                filament_exact::PathSegment::Text("expression".to_owned()),
                filament_exact::PathSegment::Text("binary".to_owned()),
                filament_exact::PathSegment::Node(charged.clone()),
                filament_exact::PathSegment::Node(int_type.clone()),
                filament_exact::PathSegment::Text("7".to_owned()),
                filament_exact::PathSegment::Text("filament.op.integer.eq".to_owned()),
            ],
            0,
        )
        .expect("literal comparison key is valid");
        let literal_witness = serde_json::json!({
            "deciding_comparison": {
                "node_id": fsl_foundation::node_wire::node_key_to_text(&literal_comparison)
                    .expect("literal comparison encodes")
            },
            "operands": [
                {"kind": "integer", "decimal": "4000"},
                {"kind": "integer", "decimal": "7"}
            ]
        });
        assert_eq!(
            witness_line(&literal_witness, &sources).as_deref(),
            Some("  witness: self.charged = 4000, operand 2 = 7")
        );

        let long = "self.".to_owned() + &"a".repeat(61);
        let expected = "self.".to_owned() + &"a".repeat(55) + "...";
        assert_eq!(truncate_spelling(&long), expected);

        let many_operands = serde_json::json!({
            "operands": (0..10)
                .map(|index| serde_json::json!({"kind": "integer", "decimal": index.to_string()}))
                .collect::<Vec<_>>()
        });
        assert_eq!(
            witness_line(&many_operands, &RenderSources::from_sources([])).as_deref(),
            Some("  witness: operand 1 = 0, operand 2 = 1, operand 3 = 2, operand 4 = 3, operand 5 = 4, operand 6 = 5, operand 7 = 6, operand 8 = 7, ... (2 more)")
        );

        let without_map = RenderSources::from_sources(Vec::new());
        assert_eq!(
            witness_line(&witness, &without_map).as_deref(),
            Some("  witness: operand 1 = 4000, operand 2 = 4200")
        );

        let partial_map = PackageSourceMap::from_entries([(
            occurrence(charged),
            vec![region_for("self.charged")],
        )])
        .expect("partial fixture source map is valid");
        let partial_sources = RenderSources {
            sources: vec![source],
            source_map: Some(Arc::new(partial_map)),
        };
        assert_eq!(
            witness_line(&witness, &partial_sources).as_deref(),
            Some("  witness: self.charged = 4000, operand 2 = 4200")
        );
    }

    /// Fixture for witness naming: a comparison node over `children` (each an
    /// expression node, ordinal = position) with a source map built from
    /// `entries` (node ordinal, occurrence ordinal, start, end) over `text`.
    struct WitnessFixture {
        witness: serde_json::Value,
        sources: RenderSources,
    }

    fn witness_fixture(
        text: &str,
        child_count: usize,
        entries: &[(usize, u64, u64, u64)],
        comparison_region: Option<(u64, u64)>,
        operand_count: usize,
    ) -> WitnessFixture {
        use filament_semantic_value::provenance::OccurrenceKey;

        let source = source_under("fixture", "rules/fixture.fsl", text);
        let region = |start: u64, end: u64| {
            SourceRegion::new(source.reference().clone(), start, end).expect("region is ordered")
        };
        let key = |path: Vec<filament_exact::PathSegment>, ordinal| {
            filament_exact::NodeKey::new("fixture", path, ordinal).expect("fixture key is valid")
        };
        let text_segment = |text: &str| filament_exact::PathSegment::Text(text.to_owned());
        let children: Vec<_> = (0..child_count)
            .map(|ordinal| {
                key(
                    vec![text_segment("expression"), text_segment("query")],
                    ordinal as u64,
                )
            })
            .collect();
        let mut path = vec![text_segment("expression"), text_segment("binary")];
        path.extend(
            children
                .iter()
                .cloned()
                .map(filament_exact::PathSegment::Node),
        );
        path.push(text_segment("filament.op.integer.eq"));
        let comparison = key(path, 0);
        let occurrence = |node: filament_exact::NodeKey, ordinal| {
            OccurrenceKey::new(
                node,
                filament_exact::Origin::new(filament_exact::Role::new("expression"), ordinal),
            )
        };
        let mut map_entries: Vec<(OccurrenceKey, Vec<SourceRegion>)> = entries
            .iter()
            .map(|&(child, ordinal, start, end)| {
                (
                    occurrence(children[child].clone(), ordinal),
                    vec![region(start, end)],
                )
            })
            .collect();
        if let Some((start, end)) = comparison_region {
            map_entries.push((occurrence(comparison.clone(), 0), vec![region(start, end)]));
        }
        let map = PackageSourceMap::from_entries(map_entries).expect("fixture map is valid");
        let witness = serde_json::json!({
            "deciding_comparison": {
                "node_id": fsl_foundation::node_wire::node_key_to_text(&comparison)
                    .expect("comparison encodes"),
                "role": "expression",
                "ordinal": 0
            },
            "operands": (0..operand_count)
                .map(|value| serde_json::json!({"kind": "integer", "decimal": value.to_string()}))
                .collect::<Vec<_>>()
        });
        WitnessFixture {
            witness,
            sources: RenderSources {
                sources: vec![source],
                source_map: Some(Arc::new(map)),
            },
        }
    }

    fn line_of(fixture: &WitnessFixture) -> Option<String> {
        witness_line(&fixture.witness, &fixture.sources)
    }

    /// Provenance: QSL-2871.
    #[test]
    #[trace("FR-865-AC-2")]
    fn witness_operand_count_mismatch_names_no_operand() {
        let text = "aaaa = bbbb";
        let entries = [(0, 0, 0, 4), (1, 0, 7, 11)];
        let matching = witness_fixture(text, 2, &entries, None, 2);
        assert_eq!(
            line_of(&matching).as_deref(),
            Some("  witness: aaaa = 0, bbbb = 1")
        );
        let one = witness_fixture(text, 2, &entries, None, 1);
        assert_eq!(line_of(&one).as_deref(), Some("  witness: operand 1 = 0"));
        let three = witness_fixture(text, 2, &entries, None, 3);
        assert_eq!(
            line_of(&three).as_deref(),
            Some("  witness: operand 1 = 0, operand 2 = 1, operand 3 = 2")
        );
    }

    /// Provenance: QSL-2871.
    #[test]
    #[trace("FR-865-AC-2")]
    fn witness_spelling_collapses_whitespace_and_caps_characters() {
        let multi_line = "self.charged  +\n\t   self.fee  = self.total";
        let end_first = multi_line.find("  =").expect("fixture has the operator") as u64;
        let start_second = multi_line
            .find("self.total")
            .expect("fixture has the total") as u64;
        let fixture = witness_fixture(
            multi_line,
            2,
            &[
                (0, 0, 0, end_first),
                (1, 0, start_second, multi_line.len() as u64),
            ],
            None,
            2,
        );
        assert_eq!(
            line_of(&fixture).as_deref(),
            Some("  witness: self.charged + self.fee = 0, self.total = 1")
        );

        // The cap counts characters, not bytes: 61 two-byte characters cut to 60.
        let wide = "é".repeat(61);
        let text = format!("{wide} = x");
        let fixture = witness_fixture(
            &text,
            2,
            &[
                (0, 0, 0, wide.len() as u64),
                (1, 0, text.len() as u64 - 1, text.len() as u64),
            ],
            None,
            2,
        );
        let expected = format!("  witness: {}... = 0, x = 1", "é".repeat(60));
        assert_eq!(line_of(&fixture), Some(expected));
    }

    /// Provenance: QSL-2871.
    #[test]
    #[trace("FR-865-AC-2")]
    fn witness_without_operands_prints_no_line() {
        let sources = RenderSources::from_sources([]);
        for witness in [
            serde_json::json!({"quantifier": "forall"}),
            serde_json::json!({"operands": null, "deciding_comparison": null}),
            serde_json::json!({"operands": []}),
        ] {
            assert_eq!(witness_line(&witness, &sources), None);
        }
    }

    /// Provenance: QSL-2871.
    #[test]
    #[trace("FR-865-AC-2")]
    fn witness_shared_node_names_only_from_the_comparisons_own_region() {
        // Operand 0 also occurs in a different rule with another spelling.
        let text = "aaaa = bbbb; zzzz";
        let entries = [(0, 0, 0, 4), (0, 1, 13, 17), (1, 0, 7, 11)];
        let bounded = witness_fixture(text, 2, &entries, Some((0, 11)), 2);
        assert_eq!(
            line_of(&bounded).as_deref(),
            Some("  witness: aaaa = 0, bbbb = 1")
        );
        // Region unknown: the differing spellings are a doubt for that operand.
        let unbounded = witness_fixture(text, 2, &entries, None, 2);
        assert_eq!(
            line_of(&unbounded).as_deref(),
            Some("  witness: operand 1 = 0, bbbb = 1")
        );
        // Differing spellings inside the region are a doubt too.
        let both_inside = witness_fixture(text, 2, &entries, Some((0, 17)), 2);
        assert_eq!(
            line_of(&both_inside).as_deref(),
            Some("  witness: operand 1 = 0, bbbb = 1")
        );
    }

    /// Provenance: QSL-2871.
    #[test]
    #[trace("FR-865-AC-2")]
    fn witness_unreadable_regions_fall_back_without_panicking() {
        let text = "é = bbbb";
        // Out of range, and a region starting inside the two-byte character.
        let out_of_range = witness_fixture(text, 2, &[(0, 0, 0, 500), (1, 0, 5, 9)], None, 2);
        assert_eq!(
            line_of(&out_of_range).as_deref(),
            Some("  witness: operand 1 = 0, bbbb = 1")
        );
        let split = witness_fixture(text, 2, &[(0, 0, 1, 2), (1, 0, 5, 9)], None, 2);
        assert_eq!(
            line_of(&split).as_deref(),
            Some("  witness: operand 1 = 0, bbbb = 1")
        );

        // A region in a source that was not provided (a multi-file package).
        let mut other = witness_fixture(text, 2, &[(0, 0, 0, 2), (1, 0, 5, 9)], None, 2);
        other.sources.sources = vec![source_under("elsewhere", "rules/other.fsl", text)];
        assert_eq!(
            line_of(&other).as_deref(),
            Some("  witness: operand 1 = 0, operand 2 = 1")
        );
    }

    /// Provenance: QSL-2871.
    #[test]
    #[trace("FR-865-AC-2")]
    fn json_outcome_render_does_not_consult_optional_witness_source_map() {
        let document = OutcomeDocument::settled(
            fsl_replay::Operation::Monitor,
            Some(fsl_replay::OutcomeStage::S6a),
            vec![fsl_replay::OutcomeItem::undefined_evaluation(
                fsl_foundation::RequestIndex::new(0),
                "position 1",
                "division-by-zero",
            )],
        );
        let without_map = render_outcome(
            &document,
            RenderForm::Json,
            &RenderSources::from_sources([]),
            RenderLimits::default(),
            &Cancel::new(),
        )
        .expect("the JSON document renders");
        let with_map = render_outcome(
            &document,
            RenderForm::Json,
            &RenderSources::from_sources([]).with_source_map(Arc::new(
                fsl_foundation::source::provenance::PackageSourceMap::default(),
            )),
            RenderLimits::default(),
            &Cancel::new(),
        )
        .expect("the JSON document renders with retained source correspondence");

        assert_eq!(with_map.value().bytes(), without_map.value().bytes());
    }

    #[test]
    #[trace("TC-2455", "FR-865-AC-2")]
    fn text_outcome_renders_execute_results_and_indeterminate_exit_code() {
        use fsl_replay::spine::{CallIncomplete, CallOutcome, CallValue};

        let completed = OutcomeDocument::from_call(
            &mut CallOutcome::Completed(CallValue::Written(serde_json::json!({"integer": "7"}))),
            None,
        )
        .expect("non-semantic outcome serializes");
        let undefined = OutcomeDocument::from_call(
            &mut CallOutcome::Undefined {
                reason: "sum-out-of-domain",
                location: None,
            },
            None,
        )
        .expect("non-semantic outcome serializes");
        let incomplete = OutcomeDocument::from_call(
            &mut CallOutcome::Incomplete(CallIncomplete {
                record: filament_exact::Incomplete {
                    limit_kind: filament_exact::LimitKind::WorkUnits,
                    limit: 0,
                    consumed: 0,
                    next_charge: filament_exact::Integer::from(1_u64),
                    charge_point: filament_exact::ChargePoint::FunctionCall,
                },
                location: None,
            }),
            None,
        )
        .expect("non-semantic outcome serializes");
        let render =
            |document: &OutcomeDocument| text_of(document, &RenderSources::from_sources([]));

        assert!(render(&completed).ends_with("result: completed {\"value\":{\"integer\":\"7\"}}\n"));
        assert!(
            render(&undefined).ends_with("result: undefined {\"reason\":\"sum-out-of-domain\"}\n")
        );
        let incomplete_text = render(&incomplete);
        assert!(incomplete_text.starts_with("execute: incomplete (exit 22) at stage execution\n"));
        assert!(
            incomplete_text.contains("result: incomplete "),
            "{incomplete_text}"
        );
        assert!(
            incomplete_text.contains("accounting.work_units"),
            "{incomplete_text}"
        );

        let indeterminate = OutcomeDocument::new(
            fsl_replay::Operation::Analyze,
            None,
            Category::Indeterminate,
        );
        assert!(render(&indeterminate).starts_with("analyze: indeterminate (exit 11)\n"));
    }

    #[test]
    fn replay_text_faults_on_missing_results_and_row_labels() {
        use fsl_replay::{Operation, OutcomeDocument, OutcomeStage};

        let limits = RenderLimits::default();
        let cancel = Cancel::new();
        let render = |result| {
            let document =
                OutcomeDocument::new(Operation::Replay, Some(OutcomeStage::S8), Category::Success)
                    .with_raw_result_for_test(result);
            render_outcome(
                &document,
                RenderForm::Text,
                &RenderSources::from_sources([]),
                limits,
                &cancel,
            )
        };

        assert!(render(serde_json::json!({"kind": "replayed"})).is_err());
        assert!(render(serde_json::json!({
            "kind": "replayed",
            "results": [{"settlement": "inconclusive"}]
        }))
        .is_err());
        assert!(render(serde_json::json!({
            "kind": "replayed",
            "results": [{"arm": "input"}]
        }))
        .is_err());
    }

    fn document_at(stage: Option<fsl_replay::OutcomeStage>) -> OutcomeDocument {
        OutcomeDocument::new(fsl_replay::Operation::Check, stage, Category::Success)
    }

    /// FR-865-AC-9, AC-10, AC-11 (TC-3197): the header names each stage in
    /// words, the function maps the labels and leaves an unknown one alone, and
    /// the JSON keeps the label.
    #[test]
    #[trace("TC-3197", "FR-865-AC-9", "FR-865-AC-10", "FR-865-AC-11")]
    fn header_names_the_stage_in_words_and_json_keeps_the_label() {
        use fsl_replay::OutcomeStage as Stage;
        let table = [
            (Stage::S0, "S0", "source"),
            (Stage::S1, "S1", "syntax"),
            (Stage::S2, "S2", "forms"),
            (Stage::I1, "I1", "intake"),
            (Stage::S3, "S3", "checking"),
            (Stage::S4, "S4", "packaging"),
            (Stage::S5, "S5", "contract"),
            (Stage::S6a, "S6a", "execution"),
            (Stage::S6b, "S6b", "proof"),
            (Stage::S6c, "S6c", "model-checking"),
            (Stage::S7, "S7", "witness"),
            (Stage::S8, "S8", "replay"),
        ];
        for (stage, label, word) in table {
            let document = document_at(Some(stage));
            let text = text_of(&document, &RenderSources::from_sources([]));
            assert_eq!(
                text,
                format!("check: success (exit 0) at stage {word}\n"),
                "{label}"
            );
            assert!(!text.contains(label), "{text}");
            assert_eq!(stage_word(label), word);
            let wire: serde_json::Value =
                serde_json::from_slice(&document.to_bytes().unwrap()).unwrap();
            assert_eq!(wire["last_stage"], label);
        }
        assert_eq!(
            text_of(&document_at(None), &RenderSources::from_sources([])),
            "check: success (exit 0)\n"
        );
        assert_eq!(stage_word("I2"), "imports");
        assert_eq!(stage_word("X9"), "X9");
        assert_eq!(stage_word(""), "");
    }

    /// FR-865-AC-12 to AC-15 (TC-3198): the text of a `packaged` result is
    /// written from the document alone.
    #[test]
    #[trace(
        "TC-3198",
        "FR-865-AC-12",
        "FR-865-AC-13",
        "FR-865-AC-14",
        "FR-865-AC-15"
    )]
    fn packaged_result_text_says_what_was_produced_and_where() {
        use fsl_replay::OutcomeStage as Stage;
        let package = |stage| {
            OutcomeDocument::new(
                fsl_replay::Operation::Package,
                Some(stage),
                Category::Success,
            )
        };
        let sources = RenderSources::from_sources([]);
        let header = "package: success (exit 0) at stage packaging\n";
        assert_eq!(
            text_of(
                &package(Stage::S4).with_packaged(
                    1234,
                    Some("reqs/spine.package.json".to_owned()),
                    None
                ),
                &sources
            ),
            format!("{header}produced: checked package (1234 bytes)\nwritten to: reqs/spine.package.json\n")
        );
        assert_eq!(
            text_of(&package(Stage::S4).with_packaged(1234, None, None), &sources),
            format!("{header}produced: checked package (1234 bytes)\nnothing written: no --output option, output member or handoff member was given\n")
        );
        assert_eq!(
            text_of(
                &package(Stage::S4).with_packaged(1234, None, Some("reqs/handoff".to_owned())),
                &sources
            ),
            format!("{header}produced: checked package (1234 bytes)\nhandoff written to: reqs/handoff\n")
        );
        assert_eq!(
            text_of(
                &package(Stage::S4).with_packaged(
                    0,
                    Some("p.json".to_owned()),
                    Some("h".to_owned())
                ),
                &sources
            ),
            format!("{header}produced: checked package (0 bytes)\nwritten to: p.json\nhandoff written to: h\n")
        );
        assert_eq!(
            text_of(&package(Stage::I1).with_packaged(9, None, None), &sources),
            "package: success (exit 0) at stage intake\nproduced: checked package (9 bytes)\nnothing written: no --output option, output member or handoff member was given\n"
        );
        assert_eq!(
            text_of(&package(Stage::I1), &sources),
            "package: success (exit 0) at stage intake\n"
        );
    }

    /// FR-865-AC-23, AC-24 (TC-3199): the text renders the hint of each of the
    /// nine kinds byte for byte as the JSON `hint` holds it, and never the
    /// pair's old catalog text.
    #[test]
    #[trace("TC-3199", "FR-865-AC-23", "FR-865-AC-24")]
    fn each_selection_hint_renders_as_the_json_hint() {
        use fsl_replay::outcome::hint::MissingSelection;
        for kind in MissingSelection::ALL {
            let document = OutcomeDocument::new(
                fsl_replay::Operation::Check,
                Some(fsl_replay::OutcomeStage::I1),
                Category::Refusal,
            )
            .with_diagnostics(vec![fsl_replay::OutcomeDiagnostic::new(
                Some("missing-selection"),
                "missing_import",
                None,
                "missing",
            )
            .with_selection(Some(kind))]);
            let wire: serde_json::Value =
                serde_json::from_slice(&document.to_bytes().unwrap()).unwrap();
            let hint = wire["diagnostics"][0]["hint"].as_str().expect("a hint");
            let text = text_of(&document, &RenderSources::from_sources([]));
            assert!(
                text.lines().any(|line| line == format!("  hint: {hint}")),
                "{kind:?}: {text}"
            );
            assert!(!text.contains("Import the package that supplies the selected name."));
        }
    }
}
