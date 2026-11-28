// SPDX-License-Identifier: AGPL-3.0-or-later
//! Generated comparisons for routes that build the same timed probability.

use filament_exact::{Cancel, Integer, Rational};
use fsl_analyze::exact_probabilistic::ProductRefusal;
use fsl_analyze::exact_probabilistic::{
    build_product, decide_reachability, ExactProbLimits, ExtRational, ProbBuild, ProductRequest,
    UnboundedObjective,
};
use fsl_conformance::{run_differential, DifferentialReport, GeneratedModel, RouteResult};
use fsl_eval::model_subject::ModelSubject;
use ix_trace_rs::trace;
use serde_json::json;

fn ratio(numerator: i64, denominator: i64) -> Rational {
    Rational::new(Integer::from(numerator), Integer::from(denominator)).expect("nonzero")
}

fn retx_document() -> Vec<u8> {
    let mut document: serde_json::Value = serde_json::from_slice(&crate::timed_world::document(
        &["x"],
        &[("send", &["late", "x"])],
    ))
    .expect("the timed fixture is JSON");
    document["types"][1]["operations"][0]["params"] = json!([{
        "identity": crate::timed_world::ident("Call/send/lost"),
        "name": "lost",
        "typeRef": "ix://filament/native/Boolean",
        "presence": "required",
        "nullable": false,
        "defaultKind": "none",
        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
        "origin": {"source": {"sourceIdentity": crate::timed_world::ident("spec"),
            "path": "spec.fspec", "startLine": 1, "startColumn": 1}},
    }]);
    serde_json::to_vec(&document).expect("serializes")
}

fn timed_models() -> impl Iterator<Item = GeneratedModel> {
    const SEED: u64 = 0x5145_4C2D_3334_3534;
    (0..6_u64).map(|index| {
        let lost = ((SEED ^ index.wrapping_mul(0x9E37_79B9)) % 3) + 1;
        let unit = format!(
            "{}\
             pre Send using v on M::Call::send {{ not self.late and self.x >= 1 ms }}\n\
             post Sent using v on M::Call::send {{ self.late = not lost and self.x = 0 ms }}\n\
             random M::Call::send(lost) ~ {{ true: {lost}, false: {} }};\n\
             time invariant Deadline when {{ not self.late }} {{ self.x <= 2 ms }}\n\
             probabilistic Generated using inf on M over (c: M::Call) under every scheduler on origin {{ \
             probability >= rational(1, 2) [ eventually holds(c.late) ] }}\n",
            crate::timed_world::DENSE,
            10 - lost,
        );
        GeneratedModel {
            seed: SEED,
            index,
            source: unit.into_bytes(),
        }
    })
}

fn route(model: &GeneratedModel, guard: &str) -> RouteResult<(Rational, Rational), String> {
    let Ok(source) = std::str::from_utf8(&model.source) else {
        return RouteResult::NonDecision("generated-source-is-utf8".to_owned());
    };
    let body = source.replace("self.x >= 1 ms", guard);
    let world = crate::timed_world::world(
        &retx_document(),
        "profile ev = \"filament.temporal.timed/v1\";\n\
         profile inf = \"filament.temporal.infinite-trace/v1\";\n",
        &body,
    );
    let Some(claim) = world
        .package
        .graph()
        .probabilistic_model()
        .claim("Generated")
    else {
        return RouteResult::NonDecision("generated-claim-checks".to_owned());
    };
    let build = build_product(
        ProductRequest {
            subject: ModelSubject {
                simulation: world.request(),
                proof_bounds: Vec::new(),
            },
            claim,
            limits: ExactProbLimits::default(),
        },
        &Cancel::new(),
    );
    let product = match build {
        Ok(ProbBuild::Built(product)) => product,
        Ok(other) => return RouteResult::NonDecision(format!("non-built:{other:?}")),
        Err(reason) => return nondecision(reason),
    };
    let target: Vec<bool> = product.labels.iter().map(|labels| labels[0]).collect();
    let start = product.initial[0].2.index();
    let limits = ExactProbLimits::default();
    let mut extrema = Vec::with_capacity(2);
    for objective in [UnboundedObjective::Min, UnboundedObjective::Max] {
        match decide_reachability(&product, &target, objective, &limits, &Cancel::new()) {
            Ok(result) => match result.values[start].clone() {
                ExtRational::Finite(value) => extrema.push(value),
                other => return RouteResult::NonDecision(format!("non-finite:{other:?}")),
            },
            Err(error) => return RouteResult::NonDecision(format!("decision-refused:{error:?}")),
        }
    }
    let [minimum, maximum] = extrema.as_slice() else {
        unreachable!("both scheduler objectives were computed")
    };
    RouteResult::Decided((minimum.clone(), maximum.clone()))
}

fn nondecision<T>(reason: ProductRefusal) -> RouteResult<T, String> {
    RouteResult::NonDecision(format!("{reason:?}"))
}

/// FR-204-AC-13 / TC-2172: equivalent generated retry models agree when
/// dispatched through the digital-clock and clock-region constructions.
#[trace("TC-2172", "FR-204-AC-13")]
#[test]
fn generated_digital_and_region_routes_agree() {
    let report: DifferentialReport<(Rational, Rational), String> = run_differential(
        timed_models(),
        "digital",
        |model| route(model, "self.x >= 1 ms"),
        "region",
        |model| route(model, "self.x > 0 ms"),
        |digital, region| digital == region,
        6,
        6,
    );
    assert_eq!(report.generated, 6);
    let exclusions: Vec<_> = report
        .exclusions
        .iter()
        .map(|exclusion| {
            (
                exclusion.model.seed,
                exclusion.model.index,
                exclusion.left.as_deref(),
                exclusion.right.as_deref(),
            )
        })
        .collect();
    assert!(
        report.comparable > 0,
        "at least one pair must decide; exclusions: {exclusions:?}"
    );
    let findings: Vec<_> = report
        .findings
        .iter()
        .map(|finding| {
            (
                finding.model.seed,
                finding.model.index,
                String::from_utf8_lossy(&finding.model.source),
                &finding.left,
                &finding.right,
            )
        })
        .collect();
    assert_eq!(report.disagreements, 0, "generated findings: {findings:?}");
}
