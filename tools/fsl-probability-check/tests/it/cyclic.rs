// SPDX-License-Identifier: AGPL-3.0-or-later
//! Real cyclic proofs cross a fresh qualified-core process boundary.

use super::bounded::{
    alter_keys, document, key, mutate, run, run_with, try_replace_source, try_request_with,
};
use fsl_analyze::exact_probabilistic::ExactProbLimits;
use ix_trace_rs::trace;
use serde_json::{json, Value};

const SNAPSHOT: &[u8] = include_bytes!("../fixtures/link.snapshot.json");

fn domain() -> String {
    include_str!("../fixtures/reward.semantic-ir.json").replace(
        "\"typeRef\":\"ix://filament/native/Boolean\"}],\"post\"",
        "\"typeRef\":\"ix://test/link/Attempts\"}],\"post\"",
    )
}

fn model(transient: bool) -> String {
    let language = include_str!("../fixtures/link.native")
        .lines()
        .next()
        .unwrap();
    let (post, weights) = if transient {
        ("self.attempts - (if pre(self.attempts) = 0 then 1 else if lost = 0 then 0 else 2) = 0 and self.delivered = (pre(self.attempts) = 1 and lost = 1)", "0: 2, 1: 1, 2: 1")
    } else {
        (
            "self.attempts - (if lost = 0 then 0 else 2) = 0 and self.delivered = (lost = 1)",
            "0: 1, 1: 1, 2: 1",
        )
    };
    format!(
        "{language}\n\
        profile v = \"filament.model.complete/v1\";\n\
        profile inf = \"filament.temporal.infinite-trace/v1\";\n\
        model M = \"test/link\";\n\
        pre A using v on M::Msg::send_a {{ self.attempts < 2 or self.delivered }}\n\
        post A_done using v on M::Msg::send_a {{ {post} }}\n\
        pre B using v on M::Msg::send_b {{ false }}\n\
        post B_done using v on M::Msg::send_b {{ self.attempts = 0 and not self.delivered }}\n\
        pre C using v on M::Msg::send_c {{ false }}\n\
        post C_done using v on M::Msg::send_c {{ self.attempts = 0 and not self.delivered }}\n\
        random Msg::send_a(lost) ~ {{ {weights} }};\n\
        random Msg::send_b(lost) ~ {{ 0: 1, 1: 1, 2: 1 }};\n\
        random Msg::send_c(lost) ~ {{ 0: 1, 1: 1, 2: 1 }};\n\
        terminal Stop using v on M when {{ self.attempts = 2 and not self.delivered }};\n"
    )
}

fn claim(model: &str, scheduler: &str, op: &str, threshold: &str, target: &str) -> String {
    format!("{model}\nprobabilistic Likely using inf on M over (m: M::Msg) under {scheduler} on origin {{ probability {op} {threshold} [ eventually holds({target}) ] }}\n")
}

fn proof(source: &str) -> Result<Value, filament_exact::Stop> {
    let (request, settlement) = try_request_with(
        source,
        SNAPSHOT,
        ExactProbLimits::default(),
        domain().as_bytes(),
    )?;
    Ok(request
        .unwrap_or_else(|| panic!("cyclic proof must retain a document: {settlement:?}\n{source}")))
}

fn accepted(request: &Value, n: &str, d: &str) {
    let (code, output) = run(request);
    assert_eq!(code, 0, "{output}");
    assert_eq!(output["value"], json!({"numerator": n, "denominator": d}));
}

#[trace("TC-636", "FR-201-AC-23", "FR-201-AC-24", "FR-282-AC-18")]
#[test]
fn self_loop_and_transient_scc_accept_exact_values_and_shortest_distances(
) -> Result<(), filament_exact::Stop> {
    for transient in [false, true] {
        for op in [">=", "<="] {
            let source = claim(
                &model(transient),
                "every scheduler",
                op,
                "rational(1,2)",
                "m.delivered",
            );
            let request = proof(&source)?;
            accepted(&request, "1", "2");
            let doc = document(&request);
            assert_eq!(
                doc["objective"]["profile"],
                "filament.probability-objective/cyclic-dtmc-eventual/v1"
            );
            assert_eq!(
                doc["values"].as_array().unwrap().len(),
                if transient { 4 } else { 3 }
            );
            let ranks: Vec<_> = doc["ranking"]
                .as_array()
                .unwrap()
                .iter()
                .map(|row| row["rank"].as_u64().unwrap())
                .collect();
            let initial = doc["ranking"]
                .as_array()
                .unwrap()
                .iter()
                .max_by_key(|row| row["rank"].as_u64().unwrap())
                .unwrap()["state"]
                .clone();
            assert_eq!(
                ranks.iter().copied().max(),
                Some(if transient { 2 } else { 1 })
            );
            for row in doc["values"].as_array().unwrap() {
                let full = key(&row["state"]);
                assert!(!full[1].is_null());
                assert_eq!(
                    &full.as_array().unwrap()[5..],
                    &[Value::Null, Value::Null, Value::Null]
                );
            }
            let mut stronger = request.clone();
            try_replace_source(
                &mut stronger,
                &claim(
                    &model(transient),
                    "every scheduler",
                    op,
                    if op == ">=" {
                        "rational(3,5)"
                    } else {
                        "rational(2,5)"
                    },
                    "m.delivered",
                ),
            )?;
            let (code, output) = run(&stronger);
            assert_eq!(code, 1, "{output}");
            assert_eq!(output["rule"], "threshold-missed");
            assert_eq!(output["at"]["product_key"], initial);
            let wrong = mutate(&request, |doc| {
                for row in doc["ranking"].as_array_mut().unwrap() {
                    if row["rank"] == 2 {
                        row["rank"] = json!(1);
                    } else if row["rank"] == 1 && !transient {
                        row["rank"] = json!(2);
                    }
                }
            });
            let (code, output) = run(&wrong);
            assert_eq!(code, 1, "{output}");
            assert_eq!(output["rule"], "rank-broken");
            assert_eq!(output["at"]["product_key"], initial);
        }
    }
    Ok(())
}

#[trace("TC-636", "FR-201-AC-23", "FR-201-AC-25", "FR-282-AC-18")]
#[trace("FR-202-AC-21")]
#[test]
fn target_free_recurrence_forces_zero_and_early_target_cannot_hide_scheduler_choice(
) -> Result<(), filament_exact::Stop> {
    let closed = model(true).replace("0: 2, 1: 1, 2: 1", "0: 1");
    let source = claim(
        &closed,
        "every scheduler",
        "<=",
        "rational(1,2)",
        "m.delivered",
    );
    let request = proof(&source)?;
    accepted(&request, "0", "1");
    let wrong = mutate(&request, |doc| {
        for row in doc["values"].as_array_mut().unwrap() {
            row["value"] = json!({"numerator":"1", "denominator":"2"});
        }
    });
    let (code, output) = run(&wrong);
    assert_eq!(code, 1, "{output}");
    assert_eq!(output["rule"], "inequality-fails");
    assert_eq!(
        output["at"]["product_key"],
        document(&request)["values"][0]["state"]
    );
    let source = claim(
        &model(false),
        "every scheduler",
        ">=",
        "rational(1,2)",
        "m.delivered",
    );
    let request = proof(&source)?;
    let choices = model(false).replace(
        "pre B using v on M::Msg::send_b { false }",
        "pre B using v on M::Msg::send_b { self.delivered }",
    );
    let mut changed = request.clone();
    try_replace_source(
        &mut changed,
        &claim(
            &choices,
            "every scheduler",
            ">=",
            "rational(1,2)",
            "m.delivered",
        ),
    )?;
    let (code, output) = run(&changed);
    assert_ne!(
        code, 0,
        "an original choice beyond target must not be accepted: {output}"
    );
    assert_eq!(output["status"], "unsupported");
    let equal_choices = model(false)
        .replace("pre B using v on M::Msg::send_b { false }", "pre B using v on M::Msg::send_b { self.attempts < 2 or self.delivered }")
        .replace("post B_done using v on M::Msg::send_b { self.attempts = 0 and not self.delivered }", "post B_done using v on M::Msg::send_b { self.attempts - (if lost = 0 then 0 else 2) = 0 and self.delivered = (lost = 1) }");
    let mut equal = request;
    try_replace_source(
        &mut equal,
        &claim(
            &equal_choices,
            "every scheduler",
            ">=",
            "rational(1,2)",
            "m.delivered",
        ),
    )?;
    let (code, output) = run(&equal);
    assert_ne!(
        code, 0,
        "equal action distributions still contain a residual choice: {output}"
    );
    assert_eq!(output["status"], "unsupported");
    fsl_analyze::exact_probabilistic::reset_product_construction_counts();
    let (emitted, settlement) = try_request_with(
        &claim(
            &model(false),
            "every scheduler",
            ">=",
            "rational(3,5)",
            "m.delivered",
        ),
        SNAPSHOT,
        ExactProbLimits::default(),
        domain().as_bytes(),
    )?;
    assert!(emitted.is_none(), "cyclic threshold miss has no proof");
    // The cyclic threshold miss never enters native acyclic witness
    // construction (FR-202-AC-21): no path-set search starts, and EN-5
    // refutes it through the replayed event-avoidance subsystem certificate.
    assert_eq!(
        fsl_analyze::exact_probabilistic::product_construction_counts().path_searches,
        0
    );
    let fsl_analyze::analyze::AnalysisSettlement::Terminal(terminal) = &settlement else {
        panic!("cyclic threshold miss settles: {settlement:?}");
    };
    assert!(matches!(
        terminal.value(),
        fsl_replay::TerminalValue::Refuted
    ));
    Ok(())
}

#[trace("TC-636", "FR-201-AC-23", "FR-201-AC-25", "FR-282-AC-19")]
#[test]
fn explicit_cyclic_profile_admits_acyclic_dtmc_and_target_precedence(
) -> Result<(), filament_exact::Stop> {
    for (target, op, threshold) in [
        ("true", ">=", "rational(1,2)"),
        ("m.delivered", "<=", "rational(1,2)"),
    ] {
        let base = model(false)
            .replace("self.attempts = 2 and not self.delivered", "true")
            .replace(
                "pre A using v on M::Msg::send_a { self.attempts < 2 or self.delivered }",
                "pre A using v on M::Msg::send_a { false }",
            );
        let request = proof(&claim(&base, "every scheduler", op, threshold, target))?;
        assert_eq!(
            document(&request)["objective"]["profile"],
            "filament.probability-objective/reachability/v1"
        );
        let explicit = mutate(&request, |doc| {
            doc["objective"]["profile"] =
                json!("filament.probability-objective/cyclic-dtmc-eventual/v1")
        });
        accepted(&explicit, if target == "true" { "1" } else { "0" }, "1");
    }
    Ok(())
}

#[trace("TC-636", "FR-201-AC-24", "FR-201-AC-25", "FR-282-AC-18")]
#[test]
fn authored_workload_checks_its_resolved_rational_distribution() -> Result<(), filament_exact::Stop>
{
    let base = model(false)
        .replace("pre B using v on M::Msg::send_b { false }", "pre B using v on M::Msg::send_b { self.attempts < 2 or self.delivered }")
        .replace("post A_done using v on M::Msg::send_a { self.attempts - (if lost = 0 then 0 else 2) = 0 and self.delivered = (lost = 1) }", "post A_done using v on M::Msg::send_a { self.attempts = pre(self.attempts) and self.delivered = pre(self.delivered) }")
        .replace("post B_done using v on M::Msg::send_b { self.attempts = 0 and not self.delivered }", "post B_done using v on M::Msg::send_b { self.attempts = 2 and self.delivered = (lost = 0) }");
    let base = format!("{base}\nworkload Even on M {{ weight Msg::send_a = 1; weight Msg::send_b = 1; weight Msg::send_c = 1; }}\n");
    for op in [">=", "<="] {
        let request = proof(&claim(&base, "Even", op, "rational(1,3)", "m.delivered"))?;
        accepted(&request, "1", "3");
        assert_eq!(document(&request)["objective"]["optimization"], "workload");
        let mut stronger = request.clone();
        try_replace_source(
            &mut stronger,
            &claim(
                &base,
                "Even",
                op,
                if op == ">=" {
                    "rational(2,5)"
                } else {
                    "rational(1,4)"
                },
                "m.delivered",
            ),
        )?;
        let (code, output) = run(&stronger);
        assert_eq!(code, 1, "{output}");
        assert_eq!(output["rule"], "threshold-missed");
    }
    Ok(())
}

#[trace(
    "TC-636",
    "FR-201-AC-25",
    "FR-201-AC-26",
    "FR-282-AC-18",
    "FR-282-AC-19"
)]
#[test]
fn cyclic_evidence_mutations_and_caller_controls_prevent_acceptance(
) -> Result<(), filament_exact::Stop> {
    let base = model(false);
    let source = claim(
        &base,
        "every scheduler",
        ">=",
        "rational(1,2)",
        "m.delivered",
    );
    let request = proof(&source)?;
    for member in ["values", "ranking"] {
        let missing = mutate(&request, |doc| {
            doc[member].as_array_mut().unwrap().pop();
        });
        let (code, output) = run(&missing);
        assert_eq!(code, 1, "{output}");
        assert_eq!(output["rule"], "malformed");
        assert_eq!(output["at"], json!({"member": member}));
    }
    for changed in [
        mutate(&request, |doc| {
            alter_keys(doc, |key| key[1] = Value::Null);
        }),
        mutate(&request, |doc| {
            alter_keys(doc, |key| *key = key[4].clone());
        }),
        mutate(&request, |doc| {
            doc["objective"]["targets"] = json!([]);
        }),
        mutate(&request, |doc| {
            doc["objective"]["optimization"] = json!("maximum");
        }),
        mutate(&request, |doc| {
            for row in doc["values"].as_array_mut().unwrap() {
                if row["value"]["denominator"] == "2" {
                    row["value"] = json!({"numerator":"2", "denominator":"3"});
                }
            }
        }),
    ] {
        let (code, output) = run(&changed);
        assert_ne!(code, 0, "mutated cyclic evidence must fail: {output}");
    }
    let mut changed_source = request.clone();
    try_replace_source(
        &mut changed_source,
        &claim(
            &base.replace("0: 1, 1: 1, 2: 1", "0: 1, 1: 2, 2: 1"),
            "every scheduler",
            ">=",
            "rational(1,2)",
            "m.delivered",
        ),
    )?;
    let (code, output) = run(&changed_source);
    assert_eq!(code, 1, "{output}");
    assert_eq!(output["rule"], "inequality-fails");
    let mut equivalent = request.clone();
    try_replace_source(
        &mut equivalent,
        &claim(
            &base.replace("0: 1, 1: 1, 2: 1", "0: 2, 1: 2, 2: 2"),
            "every scheduler",
            ">=",
            "rational(1,2)",
            "m.delivered",
        ),
    )?;
    accepted(&equivalent, "1", "2");
    let mut stale = request.clone();
    stale["source"]["content"] = json!("different source bytes");
    let (code, output) = run(&stale);
    assert_ne!(code, 0, "{output}");
    assert_eq!(output["status"], "refused");
    let mut foreign = request.clone();
    foreign["item"]["ordinal"] = json!(99);
    let (code, output) = run(&foreign);
    assert_ne!(code, 0, "{output}");
    assert_eq!(output["status"], "refused");
    let (code, output) = run_with(&request, &["--cancel"]);
    assert_ne!(code, 0, "{output}");
    assert_eq!(output["status"], "stopped");
    for (name, bound) in [
        ("bytes", 1),
        ("storage_bytes", 1),
        ("states", 1),
        ("edges", 0),
        ("scalar_bits", 0),
    ] {
        let mut bounded = request.clone();
        bounded["limits"][name] = json!(bound);
        let (code, output) = run(&bounded);
        assert_ne!(code, 0, "{name}: {output}");
        assert_eq!(output["status"], "stopped", "{name}: {output}");
    }
    let mut visits = request;
    visits["limits"]["stages"]["exact_prob.max_state_edge_visits"] = json!(0);
    let (code, output) = run(&visits);
    assert_ne!(code, 0, "{output}");
    assert_eq!(output["status"], "stopped");
    assert_eq!(
        output["limit"]["setting"],
        "exact_prob.max_state_edge_visits"
    );
    assert!(output.get("value").is_none());
    Ok(())
}

#[trace("TC-636", "FR-201-AC-26", "FR-282-AC-19")]
#[test]
fn native_acyclicity_probe_uses_native_counts_and_working_storage_without_transport_bytes() {
    use filament_checked::key::DeclarationKey;
    use filament_exact::{Cancel, CancelCause};
    use fsl_eval::simulation::model::{
        ExpansionLimits, ModelSimulationRequest, ModelSystem, PopulationUniverse,
    };
    use fsl_semantics::model::observation::{DocumentRef, ObservationLimits};
    let probe = |source: &str, exact: ExactProbLimits, cancel: &Cancel| {
        let (checked, packages) = super::bounded::compile_source_with(source, domain().as_bytes());
        let initial = DocumentRef {
            authority: "test".to_owned(),
            identity: "s0".to_owned(),
        };
        let snapshots = [(initial.clone(), SNAPSHOT.to_vec())].into_iter().collect();
        let spine = fsl_replay::spine::SpineLimits::default();
        let request = ModelSimulationRequest {
            input: fsl_eval::simulation::model::ModelCheckInput::source(checked.package()),
            packages: &packages,
            snapshots: &snapshots,
            initial: vec![initial],
            universes: vec![PopulationUniverse {
                population: DeclarationKey {
                    package: "test/link".to_owned(),
                    node: "ix://test/link/msgs".to_owned(),
                },
                keys: vec!["m".to_owned()],
            }],
            limits: fsl_eval::simulation::model::SubjectRunLimits {
                normalization: spine.model,
                observation: ObservationLimits::default(),
                expansion: ExpansionLimits {
                    max_candidates: 100_000,
                },
                emit: spine.package.emit(),
            },
        };
        let system =
            super::bounded::with_route(&Cancel::new(), |ctx| ModelSystem::new(request, ctx))
                .unwrap();
        super::bounded::with_item_exec(cancel, exact.max_state_edge_visits, |exec| {
            fsl_analyze::analyze::acyclic_model_graph(&system, &exact, cancel, exec)
        })
    };
    let source = claim(
        &model(false),
        "every scheduler",
        ">=",
        "rational(3,5)",
        "m.delivered",
    );
    let mut exact = ExactProbLimits::default();
    exact.document.bytes = 0;
    assert!(matches!(probe(&source, exact, &Cancel::new()), Ok(false)));
    let terminal = source
        .replace("self.attempts = 2 and not self.delivered", "true")
        .replace(
            "pre A using v on M::Msg::send_a { self.attempts < 2 or self.delivered }",
            "pre A using v on M::Msg::send_a { false }",
        );
    assert!(matches!(probe(&terminal, exact, &Cancel::new()), Ok(true)));
    exact.model.limits.max_states = 0;
    assert!(matches!(
        probe(&source, exact, &Cancel::new()),
        Err(fsl_replay::ProbabilityDocumentError::Limit {
            limit: fsl_replay::ProbabilityDocumentLimit::States,
            bound: 0,
            ..
        })
    ));
    exact = ExactProbLimits::default();
    exact.document.storage_bytes = 0;
    assert!(matches!(
        probe(&source, exact, &Cancel::new()),
        Err(fsl_replay::ProbabilityDocumentError::Limit {
            limit: fsl_replay::ProbabilityDocumentLimit::StorageBytes,
            bound: 0,
            ..
        })
    ));
    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Requested);
    let result = probe(&source, ExactProbLimits::default(), &cancel);
    assert!(
        matches!(&result, Err(error) if super::bounded::cancel_cause_of(error) == Some(CancelCause::Requested)),
        "{result:?}"
    );
}
