// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-821: lower `quire.flow-report/v1` facts through the model-intake adapter,
//! then execute the generated request through the command's native analyze path.

use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use filament_exact::Cancel;
use fsl_analyze::analyze::document::Negotiate;
#[cfg(test)]
use fsl_route::CandidateOutcome;
use ix_trace_rs::implements;
#[cfg(test)]
use serde_json::Value;

use super::{analyze, RunResult};

static NEXT_WORKSPACE: AtomicU64 = AtomicU64::new(0);

/// A malformed report or a failure while preparing the generated native request.
#[derive(Debug, thiserror::Error)]
pub enum FlowAnalyzeError {
    /// The generated temporary workspace could not be created or written.
    #[error("cannot prepare generated flow analysis: {0}")]
    Io(#[from] std::io::Error),
    /// The flow report could not be lowered or its generated request failed.
    #[error("native flow analysis failed: {0}")]
    Native(Box<super::RunError>),
}

#[implements("FR-287-AC-15")]
fn invalid_report(reason: impl Into<String>) -> FlowAnalyzeError {
    FlowAnalyzeError::Native(Box::new(super::RunError::new(
        fsl_replay::Operation::Analyze,
        super::RunCause::AnalyzeRequest {
            member: "flow-report".to_owned(),
            reason: reason.into(),
        },
        crate::Sources::default(),
    )))
}

/// Analyze a Quire flow report through the source-driven native analyze path.
///
/// The generated semantic model contains the report's facts and resolved
/// edges. Claims are generated from rules, vocabularies, and facts only; the
/// report's `denials` member is ignored. Unsupported or malformed syntax
/// refuses the generated request as a whole, while native per-item limits and
/// outcomes are preserved by the existing analyze command.
#[ix_trace_rs::string_edge]
pub fn analyze_flow_report(
    report_bytes: &[u8],
    negotiate: &mut dyn Negotiate,
    cancel: &Cancel,
) -> Result<RunResult, FlowAnalyzeError> {
    let generated = fsl_model_intake::flow_report::lower(report_bytes)
        .map_err(|error| invalid_report(error.detail))?;
    run_generated(&generated, negotiate, cancel)
}

fn run_generated(
    generated: &fsl_model_intake::flow_report::FlowArtifacts,
    negotiate: &mut dyn Negotiate,
    cancel: &Cancel,
) -> Result<RunResult, FlowAnalyzeError> {
    let workspace = Workspace::new()?;
    workspace.write("flow.fsl", generated.source().as_bytes())?;
    workspace.write("model.json", generated.model().as_bytes())?;
    workspace.write("snapshot.json", generated.snapshot().as_bytes())?;
    workspace.write("analyze.json", generated.request().as_bytes())?;
    let mut result = analyze(&workspace.path.join("analyze.json"), negotiate, cancel)
        .map_err(FlowAnalyzeError::Native)?;
    if !generated.incomplete_items().is_empty() {
        result
            .value
            .mark_flow_items_incomplete(generated.incomplete_items());
        result.exit_code = 22;
    }
    Ok(result)
}

struct Workspace {
    path: PathBuf,
}
impl Workspace {
    fn new() -> Result<Self, std::io::Error> {
        let base = std::env::temp_dir();
        for _ in 0..64 {
            let id = NEXT_WORKSPACE.fetch_add(1, Ordering::Relaxed);
            let path = base.join(format!("fsl-flow-{}-{id}", std::process::id()));
            match std::fs::create_dir(&path) {
                Ok(()) => return Ok(Self { path }),
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => return Err(error),
            }
        }
        Err(std::io::Error::new(
            std::io::ErrorKind::AlreadyExists,
            "could not reserve a flow workspace",
        ))
    }
    fn write(&self, name: &str, bytes: &[u8]) -> Result<(), std::io::Error> {
        std::fs::write(self.path.join(name), bytes)
    }
}
impl Drop for Workspace {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.path);
    }
}

#[cfg(test)]
struct Supported;
#[cfg(test)]
impl Negotiate for Supported {
    fn negotiate(
        &mut self,
        _item: &fsl_analyze::analyze::ClaimItem,
        candidates: &CandidateOutcome,
        _bounds: &filament_exact::Bounds,
        _storage: &filament_exact::StorageBudget,
        _cancel: &filament_exact::Cancel,
    ) -> Result<
        (
            fsl_route::routing::RouteDisposition,
            Option<fsl_analyze::analyze::DispositionDiagnostic>,
        ),
        filament_exact::Stop,
    > {
        match candidates {
            CandidateOutcome::Candidates(set) => match set.candidates() {
                [candidate] => Ok((
                    fsl_route::routing::RouteDisposition::Supported(candidate.clone()),
                    None,
                )),
                _ => Ok((fsl_route::routing::RouteDisposition::Unsupported, None)),
            },
            CandidateOutcome::UnknownBackend(_) => {
                Ok((fsl_route::routing::RouteDisposition::Unsupported, None))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;
    use serde_json::json;
    use std::collections::BTreeSet;

    fn report(protected: bool) -> Vec<u8> {
        let mut connection_edges = vec![
            json!({"edge":"carries","direction":"outgoing","target":{"id":"CLASS-1"},"archetype":"classification"}),
            json!({"edge":"crosses","direction":"outgoing","target":{"id":"BOUNDARY-1"},"archetype":"boundary"}),
        ];
        let mut facts = vec![
            json!({"id":"CONN-1","path":"connections/conn.md","fields":{},"edges":connection_edges}),
            json!({"id":"CLASS-1","path":"classification/class.md","fields":{"regulated_categories":[" Health "]},"edges":[]}),
            json!({"id":"BOUNDARY-1","path":"boundary/b.md","fields":{"trust_level":" Untrusted "},"edges":[]}),
        ];
        if protected {
            facts.push(json!({"id":"CTRL-1","path":"control/c.md","fields":{"safeguards":["encrypt-in-transit"]},"edges":[]}));
            facts[0]["edges"].as_array_mut().expect("edges").push(json!({"edge":"protects","direction":"incoming","target":{"id":"CTRL-1"},"archetype":"control"}));
        }
        connection_edges.clear();
        let mut grouped =
            json!({"connection":[facts[0]],"classification":[facts[1]],"boundary":[facts[2]]});
        if protected {
            grouped["control"] = json!([facts[3]]);
        }
        let mut vocabularies = json!({
            "classification":{"regulated_categories":["health"]},
            "boundary":{"trust_level":["untrusted"]}
        });
        if protected {
            vocabularies["control"] = json!({"safeguards":["encrypt-in-transit"]});
        }
        json!({
            "schema":"quire.flow-report/v1",
            "rules":[{
                "name":"health-across-untrusted-boundary",
                "subject":["connection"],
                "match":[
                    {"path":[{"edge":"carries","direction":"outgoing","to":["classification"]}],"field":"regulated_categories","any_of":["health"]},
                    {"path":[{"edge":"crosses","direction":"outgoing","to":["boundary"]}],"field":"trust_level","any_of":["untrusted"]}
                ],
                "unless_any": if protected { vec![json!({"path":[{"edge":"protects","direction":"incoming","to":["control"]}],"field":"safeguards","any_of":["encrypt-in-transit"]})] } else { vec![] },
                "check":"health-across-untrusted-boundary","remediations":[],"_rationale":"fixture"
            }],
            "vocabularies":vocabularies,
            "facts":grouped,
            "denials":[],"remediations":[]
        }).to_string().into_bytes()
    }

    fn report_with_two_connections() -> Value {
        let mut value: Value = serde_json::from_slice(&report(false)).unwrap();
        let facts = &mut value["facts"];
        facts["connection"][0]["edges"] = json!([
            {"edge":"carries","direction":"outgoing","target":{"id":"CLASS-1"},"archetype":"classification"},
            {"edge":"carries","direction":"outgoing","target":{"id":"CLASS-2"},"archetype":"classification"},
            {"edge":"crosses","direction":"outgoing","target":{"id":"BOUNDARY-1"},"archetype":"boundary"}
        ]);
        facts["connection"].as_array_mut().unwrap().push(json!({
            "id":"CONN-2","path":"connections/conn-2.md","fields":{},"edges":[
                {"edge":"carries","direction":"outgoing","target":{"id":"CLASS-1"},"archetype":"classification"},
                {"edge":"crosses","direction":"outgoing","target":{"id":"BOUNDARY-1"},"archetype":"boundary"}
            ]
        }));
        facts["classification"].as_array_mut().unwrap().push(json!({
            "id":"CLASS-2","path":"classification/class-2.md","fields":{"regulated_categories":["Health"]},"edges":[]
        }));
        value
    }

    #[test]
    #[trace("FR-056-AC-5", "FR-821-AC-1")]
    fn generated_relationship_declarations_and_extents_reach_native_intake() {
        let report = report(false);
        let generated = fsl_model_intake::flow_report::lower(&report).expect("lower report");
        let model: Value = serde_json::from_str(generated.model()).unwrap();
        let snapshot: Value = serde_json::from_str(generated.snapshot()).unwrap();
        let expected = BTreeSet::from([
            "ix://filament/flow-report/relationship/Fact-edge0-Fact",
            "ix://filament/flow-report/relationship/Fact-edge1-Fact",
            "ix://filament/flow-report/relationship/Fact-hasValue-Fact",
        ]);
        let declarations = model["types"][0]["relationships"].as_array().unwrap();
        assert_eq!(declarations.len(), expected.len());
        assert_eq!(
            declarations
                .iter()
                .map(|relationship| relationship["identity"].as_str().unwrap())
                .collect::<BTreeSet<_>>(),
            expected,
            "every declaration has the independently expected canonical identity"
        );
        let extents = snapshot["relationships"].as_array().unwrap();
        assert_eq!(extents.len(), expected.len());
        assert_eq!(
            extents
                .iter()
                .map(|extent| extent["relationship"].as_str().unwrap())
                .collect::<BTreeSet<_>>(),
            expected,
            "every extent names its complete canonical declaration"
        );
        for extent in extents {
            assert_eq!(extent["complete"], true);
            assert!(
                !extent["instances"].as_array().unwrap().is_empty(),
                "edge and field-value extents both carry real links: {extent}"
            );
        }
        let analyzed = analyze_flow_report(&report, &mut Supported, &Cancel::new())
            .expect("generated declarations and extents pass real native intake");
        assert_eq!(
            analyzed.value.as_value()["items"][0]["record"]["result"],
            "refuted"
        );
        assert!(analyzed.value.as_value()["items"][0]["claim_name"]
            .as_str()
            .unwrap()
            .contains("subject_connection_CONN_1"));
    }

    #[test]
    #[trace("FR-821-AC-1")]
    #[trace("FR-821-AC-2")]
    #[trace("FR-821-AC-8")]
    fn native_claim_reads_report_facts_and_resolved_edges_not_denials() {
        let cancel = Cancel::new();
        let denied =
            analyze_flow_report(&report(false), &mut Supported, &cancel).expect("native analysis");
        let denied = denied.value.as_value();
        assert_eq!(denied["format"], "filament-outcome/1");
        assert_eq!(denied["items"][0]["record"]["result"], "refuted");
        let claim_name = denied["items"][0]["claim_name"]
            .as_str()
            .expect("tuple identity in native evidence");
        assert!(claim_name.contains("health_across_untrusted_boundary_subject_connection_CONN_1"));
        assert!(claim_name.contains("match_classification_CLASS_1"));
        assert!(claim_name.contains("match_boundary_BOUNDARY_1"));
        assert!(
            denied["items"][0]["counterexample"]["over_binding"]["identity"]
                .as_str()
                .expect("stable subject identity")
                // FSpec FR-181: the UTF-8 bytes of `CONN-1` in hex.
                .contains("434f4e4e2d31")
        );

        let rerun = analyze_flow_report(&report(false), &mut Supported, &Cancel::new())
            .expect("repeat native analysis");
        assert_eq!(rerun.value.as_value()["items"], denied["items"]);

        let protected = analyze_flow_report(&report(true), &mut Supported, &Cancel::new())
            .expect("native analysis");
        assert_eq!(
            protected.value.as_value()["items"][0]["record"]["result"],
            "proved"
        );
        assert_eq!(
            protected.value.as_value()["items"][0]["claim_name"],
            denied["items"][0]["claim_name"],
            "protection changes the result without changing the selected tuple identity"
        );

        let mut with_advisory_denial: Value = serde_json::from_slice(&report(true)).unwrap();
        with_advisory_denial["denials"] = json!([{"rule":"fabricated","subject":{"id":"FAKE"}}]);
        let protected_with_denial = analyze_flow_report(
            with_advisory_denial.to_string().as_bytes(),
            &mut Supported,
            &Cancel::new(),
        )
        .expect("denials are ignored as input evidence");
        assert_eq!(
            protected_with_denial.value.as_value()["items"][0]["record"]["result"],
            "proved"
        );
        assert_eq!(
            protected_with_denial.value.as_value()["items"][0]["claim_name"],
            protected.value.as_value()["items"][0]["claim_name"]
        );
    }

    #[test]
    #[trace("FR-821-AC-9")]
    fn step_require_filters_protection_endpoints_in_native_analysis() {
        let mut report: Value = serde_json::from_slice(&report(true)).expect("fixture report");
        report["rules"][0]["unless_any"][0]["path"][0]["require"] =
            json!([{"field":"safeguards","none_of":["encrypt-in-transit"]}]);
        let excluded = analyze_flow_report(
            report.to_string().as_bytes(),
            &mut Supported,
            &Cancel::new(),
        )
        .expect("valid required endpoint");
        assert_eq!(
            excluded.value.as_value()["items"][0]["record"]["result"],
            "refuted",
            "a protection endpoint excluded by require cannot satisfy unless_any"
        );

        report["rules"][0]["unless_any"][0]["path"][0]["require"] =
            json!([{"field":"safeguards","none_of":["rejected"]}]);
        let admitted = analyze_flow_report(
            report.to_string().as_bytes(),
            &mut Supported,
            &Cancel::new(),
        )
        .expect("non-matching required value admits endpoint");
        assert_eq!(
            admitted.value.as_value()["items"][0]["record"]["result"],
            "proved"
        );

        report["rules"][0]["unless_any"][0]["path"][0]["require"] =
            json!([{"field":"safeguards","in_effect":true}]);
        let no_date = analyze_flow_report(
            report.to_string().as_bytes(),
            &mut Supported,
            &Cancel::new(),
        )
        .expect("date-dependent endpoint does not satisfy protection without a report date");
        assert_eq!(
            no_date.value.as_value()["items"][0]["record"]["result"],
            "refuted"
        );

        report["rules"][0]["unless_any"][0]["path"][0]["require"] =
            json!([{"field":"validity","in_effect":true}]);
        let absent_interval = analyze_flow_report(
            report.to_string().as_bytes(),
            &mut Supported,
            &Cancel::new(),
        )
        .expect("absent date interval passes in_effect");
        assert_eq!(
            absent_interval.value.as_value()["items"][0]["record"]["result"],
            "proved"
        );
    }

    #[test]
    #[trace("FR-821-AC-3")]
    fn supported_refutations_match_the_fixture_denial_set() {
        let mut raw: Value = serde_json::from_slice(&report(false)).unwrap();
        raw["denials"] = json!([{
            "rule":"health-across-untrusted-boundary",
            "subject":{"archetype":"connection","id":"CONN-1"}
        }]);
        let expected = raw["denials"]
            .as_array()
            .unwrap()
            .iter()
            .map(|denial| {
                format!(
                    "{}:{}",
                    denial["rule"].as_str().unwrap(),
                    denial["subject"]["id"].as_str().unwrap()
                )
            })
            .collect::<BTreeSet<_>>();
        let result =
            analyze_flow_report(raw.to_string().as_bytes(), &mut Supported, &Cancel::new())
                .expect("supported report");
        let actual = result.value.as_value()["items"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|item| item["record"]["result"] == "refuted")
            .map(|item| {
                let claim = item["claim_name"].as_str().unwrap();
                assert!(claim.starts_with("FlowRule0_health_across_untrusted_boundary"));
                assert!(claim.contains("subject_connection_CONN_1"));
                "health-across-untrusted-boundary:CONN-1".to_owned()
            })
            .collect::<BTreeSet<_>>();
        assert_eq!(actual, expected);
    }

    #[test]
    #[trace("FR-821-AC-5")]
    fn item_limit_marks_only_the_overflowing_group_incomplete() {
        let generated = fsl_model_intake::flow_report::lower_with_item_limit(
            report_with_two_connections().to_string().as_bytes(),
            3,
        )
        .expect("bounded generated items");
        let result = run_generated(&generated, &mut Supported, &Cancel::new())
            .expect("native analysis keeps independent items");
        let items = result.value.as_value()["items"].as_array().unwrap();
        assert_eq!(items.len(), 2);
        assert_eq!(items[0]["record"]["result"], "incomplete");
        assert!(items[0]["claim_name"]
            .as_str()
            .unwrap()
            .contains("item_limit"));
        assert_ne!(items[1]["record"]["result"], "incomplete");
        assert!(items[1]["claim_name"].as_str().unwrap().contains("CONN_2"));
    }

    struct FirstUnsupported;

    impl Negotiate for FirstUnsupported {
        fn negotiate(
            &mut self,
            item: &fsl_analyze::analyze::ClaimItem,
            candidates: &CandidateOutcome,
            _bounds: &filament_exact::Bounds,
            _storage: &filament_exact::StorageBudget,
            _cancel: &filament_exact::Cancel,
        ) -> Result<
            (
                fsl_route::routing::RouteDisposition,
                Option<fsl_analyze::analyze::DispositionDiagnostic>,
            ),
            filament_exact::Stop,
        > {
            if item.request_index.get() == 0 {
                use fsl_analyze::analyze::{DispositionDiagnostic, Payload};
                use fsl_semantics::check::NegotiationOutcome;
                return Ok((
                    fsl_route::routing::RouteDisposition::Unsupported,
                    Some(DispositionDiagnostic {
                        code: NegotiationOutcome::UnsupportedRequestedCapability.code(),
                        payload: Payload::Kind(item.kind),
                    }),
                ));
            }
            let mut supported = Supported;
            supported.negotiate(item, candidates, _bounds, _storage, _cancel)
        }
    }

    #[test]
    #[trace("FR-821-AC-6")]
    fn unsupported_item_is_retained_while_a_supported_group_settles() {
        let result = analyze_flow_report(
            report_with_two_connections().to_string().as_bytes(),
            &mut FirstUnsupported,
            &Cancel::new(),
        )
        .expect("native analysis with one unsupported item");
        let items = result.value.as_value()["items"].as_array().unwrap();
        assert_eq!(items.len(), 3);
        assert_eq!(items[0]["record"]["result"], "unsupported");
        assert!(items[0]["claim_name"]
            .as_str()
            .unwrap()
            .contains("health_across_untrusted_boundary"));
        assert!(items[0]["record"]["diagnostic"].is_object());
        assert_ne!(items[1]["record"]["result"], "unsupported");
        assert_ne!(items[2]["record"]["result"], "unsupported");
    }

    #[test]
    #[trace("FR-821-AC-4")]
    fn directed_implications_are_native_items_and_preserve_their_order() {
        let report = json!({
            "schema":"quire.flow-report/v1",
            "rules":[
                {"name":"broad","subject":["connection"],"match":[{"path":[],"field":"risk","any_of":["high"]}],"unless_any":[],"check":"broad","remediations":[],"_rationale":"fixture"},
                {"name":"narrow","subject":["connection"],"match":[{"path":[],"field":"risk","any_of":["high"]},{"path":[],"field":"tier","any_of":["restricted"]}],"unless_any":[],"check":"narrow","remediations":[],"_rationale":"fixture"}
            ],
            "vocabularies":{},
            "facts":{"connection":[
                {"id":"C-1","path":"c1.md","fields":{"risk":"high","tier":"restricted"},"edges":[]},
                {"id":"C-2","path":"c2.md","fields":{"risk":"high","tier":"public"},"edges":[]}
            ]},
            "denials":[],"remediations":[]
        });
        let result = analyze_flow_report(
            report.to_string().as_bytes(),
            &mut Supported,
            &Cancel::new(),
        )
        .expect("native implications");
        let items = &result.value.as_value()["items"];
        assert_eq!(items.as_array().expect("ordered items").len(), 6);
        assert!(items[0]["claim_name"]
            .as_str()
            .unwrap()
            .starts_with("FlowRule0_broad_"));
        assert!(items[2]["claim_name"]
            .as_str()
            .unwrap()
            .starts_with("FlowRule1_narrow_"));
        assert_eq!(items[4]["record"]["result"], "refuted");
        assert_eq!(items[5]["record"]["result"], "proved");
    }

    #[test]
    #[trace("FR-821-AC-7")]
    fn malformed_report_refuses_the_whole_request() {
        let mut malformed: Value = serde_json::from_slice(&report(false)).unwrap();
        malformed["rules"][0]["match"][0]["path"] = json!([]);
        let refusal = analyze_flow_report(
            malformed.to_string().as_bytes(),
            &mut Supported,
            &Cancel::new(),
        )
        .expect_err("malformed report must refuse");
        let FlowAnalyzeError::Native(error) = refusal else {
            panic!("refusal must use the native request error shape");
        };
        assert!(matches!(
            error.cause,
            super::super::RunCause::AnalyzeRequest { ref member, .. } if member == "flow-report"
        ));
    }

    #[test]
    #[trace("FR-056-AC-5")]
    fn empty_array_field_is_preserved_in_the_native_snapshot() {
        let report = json!({
            "schema":"quire.flow-report/v1",
            "rules":[{
                "name":"has-labels",
                "subject":["connection"],
                "match":[{"path":[],"field":"labels","present":true}],
                "unless_any":[],
                "check":"has-labels",
                "remediations":[],
                "_rationale":"fixture"
            }],
            "vocabularies":{},
            "facts":{"connection":[
                {"id":"C-1","path":"c1.md","fields":{"labels":[]},"edges":[]},
                {"id":"C-2","path":"c2.md","fields":{},"edges":[]}
            ]},
            "denials":[],"remediations":[]
        });
        let generated = fsl_model_intake::flow_report::lower(report.to_string().as_bytes())
            .expect("lower report into native inputs");
        let snapshot: Value = serde_json::from_str(generated.snapshot()).unwrap();
        let values = snapshot["populations"][1]["objects"]
            .as_array()
            .expect("value population");
        assert_eq!(values.len(), 1);
        assert_eq!(values[0]["fields"]["field"]["text"], "labels");
        assert_eq!(values[0]["fields"]["kind"]["text"], "other");

        let has_value = snapshot["relationships"]
            .as_array()
            .unwrap()
            .iter()
            .find(|relationship| {
                relationship["relationship"].as_str().is_some_and(|name| {
                    name == "ix://filament/flow-report/relationship/Fact-hasValue-Fact"
                })
            })
            .expect("hasValue relationship extent");
        let model: Value = serde_json::from_str(generated.model()).unwrap();
        let declarations = model["types"][0]["relationships"].as_array().unwrap();
        assert_eq!(declarations.len(), 1);
        assert_eq!(declarations[0]["identity"], has_value["relationship"]);
        let links = has_value["instances"].as_array().unwrap();
        assert_eq!(links.len(), 1);
        let source = links[0]["source"]["key"].as_str().unwrap();
        assert!(source.contains("C-1"));
    }

    #[test]
    #[trace("FR-821-AC-7")]
    fn non_array_denials_refuse_the_whole_request() {
        let mut malformed: Value = serde_json::from_slice(&report(false)).unwrap();
        malformed["denials"] = json!({"fabricated":"denial"});
        let refusal = analyze_flow_report(
            malformed.to_string().as_bytes(),
            &mut Supported,
            &Cancel::new(),
        )
        .expect_err("denials must be an array even though their contents are ignored");
        let FlowAnalyzeError::Native(error) = refusal else {
            panic!("refusal must use the native request error shape");
        };
        assert!(matches!(
            error.cause,
            super::super::RunCause::AnalyzeRequest { ref member, .. } if member == "flow-report"
        ));
    }
}
