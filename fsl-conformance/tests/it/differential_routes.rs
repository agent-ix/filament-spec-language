// SPDX-License-Identifier: AGPL-3.0-or-later
//! Generated comparisons for routes that build the same timed probability.

use fsl_analyze::exact_probabilistic::ProductRefusal;
use fsl_analyze::exact_probabilistic::{
    build_product, build_product_with_region_route, decide_reachability, ExactProbLimits,
    ExtRational, ProbBuild, ProductRequest, UnboundedObjective, UnboundedResult,
};
use fsl_eval::model_subject::ModelSubject;
use fsl_qualification::{
    run_differential, DifferentialLimits, DifferentialReport, GeneratedModel, NamedRoute,
    RouteResult,
};
use ix_trace_rs::trace;
use serde_json::json;

#[path = "native_probability_operations.rs"]
mod native_probability_operations;
use native_probability_operations::NativeProbabilityOperations;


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

#[derive(Clone, Debug)]
struct ObjectiveResult {
    result: UnboundedResult,
    initial_state: usize,
}

#[derive(Clone, Debug)]
struct TimedObservation {
    minimum: ObjectiveResult,
    maximum: ObjectiveResult,
}

impl ObjectiveResult {
    fn initial_value(&self) -> Option<&ExtRational> {
        self.result.values.get(self.initial_state)
    }
}

fn timed_outcomes_agree(left: &TimedObservation, right: &TimedObservation) -> bool {
    left.minimum.initial_value() == right.minimum.initial_value()
        && left.maximum.initial_value() == right.maximum.initial_value()
}

fn route(model: &GeneratedModel, region: bool) -> RouteResult<TimedObservation, String> {
    let Ok(source) = std::str::from_utf8(&model.source) else {
        return RouteResult::NonDecision("generated-source-is-utf8".to_owned());
    };
    let world = crate::timed_world::world(
        &retx_document(),
        "profile ev = \"filament.temporal.timed/v1\";\n\
         profile inf = \"filament.temporal.infinite-trace/v1\";\n",
        source,
    );
    let Some(claim) = world
        .package
        .checked()
        .probabilistic_model()
        .claims()
        .iter()
        .zip(
            world
                .package
                .checker_record()
                .probabilistic_facts()
                .claims(),
        )
        .find(|(claim, _)| claim.name() == "Generated")
        .map(|(claim, facts)| fsl_replay::ClaimRef::new(claim, facts))
    else {
        return RouteResult::NonDecision("generated-claim-checks".to_owned());
    };
    let request = ProductRequest {
        subject: ModelSubject {
            simulation: world.request(),
            proof_bounds: Vec::new(),
        },
        claim,
        limits: ExactProbLimits::default(),
    };
    let fixture = fsl_replay_base::test_support::FixtureContext::new();
    let ctx = fsl_replay_spine::route::route_ctx(
        fixture.bounds(),
        filament_eval::StorageLimits::default(),
    );
    let mut item =
        fsl_analyze::exact_probabilistic::ItemExec::new(ctx, request.limits.max_state_edge_visits);
    let cancel = item.cancel();
    let build = if region {
        build_product_with_region_route(request, &mut item, cancel, NativeProbabilityOperations)
    } else {
        build_product(request, &mut item, cancel, NativeProbabilityOperations)
    };
    let product = match build {
        Ok(ProbBuild::Built(product)) => product,
        Ok(other) => return RouteResult::NonDecision(format!("non-built:{other:?}")),
        Err(reason) => return nondecision(reason),
    };
    let target: Vec<bool> = product.labels.iter().map(|labels| labels[0]).collect();
    let start = product.initial[0].2.index();
    let limits = ExactProbLimits::default();
    let mut objectives = Vec::with_capacity(2);
    for objective in [UnboundedObjective::Min, UnboundedObjective::Max] {
        match decide_reachability(&product, &target, objective, &limits, &item) {
            Ok(result) => match result.values.get(start) {
                Some(ExtRational::Finite(_)) => objectives.push(ObjectiveResult {
                    result,
                    initial_state: start,
                }),
                other => return RouteResult::NonDecision(format!("non-finite:{other:?}")),
            },
            Err(error) => return RouteResult::NonDecision(format!("decision-refused:{error:?}")),
        }
    }
    let [minimum, maximum] = match objectives.try_into() {
        Ok(objectives) => objectives,
        Err(_) => unreachable!("both scheduler objectives were computed"),
    };
    RouteResult::Decided(TimedObservation { minimum, maximum })
}

fn nondecision<T>(reason: ProductRefusal) -> RouteResult<T, String> {
    RouteResult::NonDecision(format!("{reason:?}"))
}

/// TC-2172: an unchanged generated retry model retains both exact solve
/// records and agrees on the initial minimum and maximum through each route.
#[trace("TC-2172")]
#[test]
fn generated_digital_and_region_routes_agree() {
    let report: DifferentialReport<TimedObservation, String> = run_differential(
        timed_models(),
        NamedRoute::new("digital", |model: &GeneratedModel| route(model, false)),
        NamedRoute::new("region", |model: &GeneratedModel| route(model, true)),
        timed_outcomes_agree,
        DifferentialLimits {
            max_models: 6,
            max_retained: 6,
        },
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
