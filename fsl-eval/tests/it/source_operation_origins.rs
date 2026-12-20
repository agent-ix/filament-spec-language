// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original invocation origins reach imported operation-contract Clock reads.

use crate::support::route;
use crate::RouteCopy as _;
use std::collections::BTreeMap;

use filament_eval::{FamilyOutcome, FamilyResult};
use filament_exact::{Identifier, LimitKind, Outcome, Value};
use filament_semantic_value::location::OperationClauseKind;
use fsl_model_intake::package_input;
use fsl_package::CheckedPackage;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::observation::{
    admit_frame_invocation, DocumentRef, FrameFacts, ObservationLimits, OperationFacts, Provisions,
};
use ix_trace_rs::trace;
use serde_json::json;

use crate::ring_queue::{self, node, CLOCKS};

fn identity(name: &str) -> DocumentRef {
    DocumentRef {
        authority: "test".into(),
        identity: name.into(),
    }
}

fn checked() -> ring_queue::Checked {
    let mut document: serde_json::Value = serde_json::from_slice(&ring_queue::clock_calls())
        .expect("actual native Clock model fixture");
    let types = document["types"]
        .as_array_mut()
        .expect("native declarations");
    let call = types
        .iter_mut()
        .find(|ty| ty["identity"] == node(CLOCKS, "Call"))
        .expect("Call declaration");
    let mut operation = ring_queue::operation(
        CLOCKS,
        "Call",
        "keep",
        &[("peer", &node(CLOCKS, "Call"))],
        Some(&node(CLOCKS, "Call")),
        &[],
    );
    operation["pre"] = json!(["RequiresOrigins"]);
    operation["post"] = json!(["EnsuresOrigins"]);
    call["operations"] = json!([operation]);
    call["clauses"] = json!([
        {"identity":node(CLOCKS,"Call/RequiresOrigins"),"clauseId":"RequiresOrigins","language":"filament",
         "text":"ref(self.x) = ref(peer.x)","origin":ring_queue::origin(CLOCKS,"Call/RequiresOrigins")},
        {"identity":node(CLOCKS,"Call/EnsuresOrigins"),"clauseId":"EnsuresOrigins","language":"filament",
         "text":"ref(result.x) = ref(peer.x)","origin":ring_queue::origin(CLOCKS,"Call/EnsuresOrigins")}
    ]);
    // This fixture consumes imported operation contracts, unlike the
    // refinement helper: keep the real intake parser edge that checks them.
    let bytes = serde_json::to_vec(&document).expect("native model bytes");
    let packages = package_input(
        [bytes.as_slice()],
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("native Clock operation package intake");
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile m = \"filament.model.complete/v1\";\n\
         profile t = \"filament.temporal.complete/v1\";\n\
         model C = {CLOCKS:?};\n\
         dimension Time;\nunit ms : Time = rational(1, 1);\n\
         time C dense unit ms;\n\
         pre Frame using v on C::Call::keep {{ true }}\n"
    );
    let context = fsl_cst::ParserContext::new();
    let parsed = fsl_cst::parse(
        &context,
        fsl_foundation::SourceIdentity::new("test", "native-operation-origins"),
        "origins.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("native unit parses");
    assert!(
        parsed.is_admissible(),
        "native source diagnostics: {:?}",
        parsed.diagnostics()
    );
    let built = fsl_forms::build_unit(&parsed).expect("native unit forms");
    let models = fsl_semantics::model::intake::admit_unit(
        &built.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("actual native selected model")
    .with_parsed_operation_clauses(|text| {
        fsl_forms::parse_clause_form(
            &context,
            text,
            fsl_cst::SyntaxLimits::default(),
            &filament_exact::Cancel::new(),
        )
    })
    .expect("actual imported requires/ensures parse");
    let graph = fsl_semantics::PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "origins".to_owned(),
        built,
        models,
        Vec::new(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("actual native operation unit assembles")
    .with_unwritten_timed_members()
    .check(
        filament_semantic_value::checking::CheckMode::Linked,
        filament_semantic_value::checking::CheckingLimits::default(),
        &fsl_eval::value::S6aRewardEvaluator,
    )
    .unwrap_or_else(|refusals| panic!("authentic imported operation clauses check: {refusals:?}"));
    ring_queue::Checked { graph, packages }
}

#[trace("FR-226-AC-13", "FR-226-AC-16", "FR-230-AC-71")]
#[test]
fn actual_invocation_origins_align_self_parameter_and_result_clock_contracts() {
    let checked = checked();
    let package = CheckedPackage::link(checked.graph);
    let graph = package.checked();
    let named = |name: &str| {
        Identifier::construct(
            name,
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("fixture identifier")
    };
    let selection = package
        .checker_record()
        .resolve_operation(&named("C"), &named("Call"), &named("keep"))
        .expect("actual operation");
    let (context, frame) = package
        .checker_record()
        .operation_frame(
            &selection,
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("actual declared empty frame");
    let facts = FrameFacts {
        context,
        frame: frame.frame().clone(),
        operation: OperationFacts {
            declaring: frame.operation().declaring().clone(),
            declaration: frame.operation().declaration().clone(),
        },
    };
    let snapshot = |label: &str, observation: &str| {
        serde_json::to_vec(&json!({
            "format":"filament.state.snapshot/v1", "identity":{"authority":"test","identity":label},
            "observation":observation,"model":{"identity":CLOCKS},
            "populations":[{"population":node(CLOCKS,"calls"),"complete":true,
                "objects":[{"key":"c1","type":node(CLOCKS,"Call"),
                    "fields":{"n":{"integer":"1"},"d":{"integer":"0"}}}]}]
        }))
        .expect("native snapshot")
    };
    let snapshots = BTreeMap::from([
        (identity("pre"), snapshot("pre", "pre")),
        (identity("post"), snapshot("post", "post")),
    ]);
    let original_reference = json!({"reference":{"population":node(CLOCKS,"calls"),"key":"c1"}});
    let invocations = BTreeMap::from([(identity("call"),serde_json::to_vec(&json!({
        "format":"filament.state.invocation/v1","identity":{"authority":"test","identity":"call"},
        "model":{"identity":CLOCKS},"context":node(CLOCKS,"Call"),"operation":"keep",
        "self":{"population":node(CLOCKS,"calls"),"key":"c1"},
        "pre":{"identity":{"authority":"test","identity":"pre"}},
        "post":{"identity":{"authority":"test","identity":"post"}},
        "parameters":{"peer":original_reference},"result":original_reference,
        "created":[],"deleted":[]
    })).expect("actual invocation"))]);
    let admitted = admit_frame_invocation(
        package.model_inputs(),
        graph.scope().types(),
        &facts,
        &checked.packages,
        ModelNormalizationLimits::default(),
        &Provisions {
            snapshots: &snapshots,
            invocations: &invocations,
        },
        &identity("call"),
        ObservationLimits::default(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("original model invocation and snapshots admit");
    let observations = admitted.operation_contract_observations();
    let population = observations
        .pre
        .environment
        .population_node(&fsl_semantics::model::key::PopulationKey::decode(node(
            CLOCKS, "calls",
        )))
        .expect("actual admitted population");
    assert_eq!(observations.self_population.as_ref(), Some(population));
    let provenance = observations
        .pre
        .environment
        .population_provenance(population)
        .expect("original snapshot admission retains receiver population authority");
    assert!(observations
        .pre
        .environment
        .population_members(&fsl_semantics::model::key::PopulationKey::decode(
            provenance.declaration().node.clone(),
        ))
        .expect("actual admitted population members")
        .contains(&observations.self_reference));
    assert!(package
        .clock_declaration_table()
        .source_declarations()
        .declaration_scope_for_node(population)
        .is_none());
    assert!(
        package
            .clock_declaration_table()
            .source_declarations()
            .catalog_scope(provenance.declaration())
            .is_none(),
        "real Model population scope uses the original admitted-declaration fallback"
    );
    assert!(
        matches!(package.clock_declaration_table().source_declarations()
        .scope(provenance.declaration()).expect("original admitted Model scope"),
        fsl_semantics::model::clock_reference::identity::DeclarationScope::Model {
            identity, declaration
        } if identity == CLOCKS && declaration == node(CLOCKS, "calls"))
    );

    assert_eq!(
        observations.value_origins.parameters["peer"].population(),
        Some(population)
    );
    assert_eq!(
        observations.value_origins.result.population(),
        Some(population)
    );
    let evaluate =
        |clause: &filament_checked::model::operation_clause::CheckedOperationClause,
         observations: &fsl_semantics::model::observation::OperationContractObservations| {
            fsl_eval::value::evaluate_operation_contract(
                &package,
                clause,
                observations,
                &mut route::root(&route::bounds()),
            )
            .expect("native operation body evaluation")
        };
    let completed_true = |evaluation: &filament_eval::Evaluation| {
        matches!(
            evaluation.outcome,
            FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(true)))
        )
    };
    let missing_origin = |evaluation: filament_eval::Evaluation| {
        let FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(cause)) = evaluation.outcome
        else {
            panic!("missing actual origin retains its original native refusal");
        };
        assert_eq!(
            cause.catalog_code(),
            filament_semantic_value::catalog::CatalogCode::new(
                "unknown_required_feature",
                "unsupported-feature"
            )
        );
        assert_eq!(
            cause
                .catalog_fields()
                .expect("original native reason")
                .get("reason")
                .map(String::as_str),
            Some("clock-owner-population-authority")
        );
    };
    let clauses = graph.operation_clauses();
    assert_eq!(clauses.len(), 2);
    for clause in clauses {
        let borrowed = fsl_semantics::model::observation::OperationContractObservations {
            pre: &observations.pre,
            post: &observations.post,
            self_reference: observations.self_reference.clone(),
            self_population: observations.self_population.clone(),
            parameters: observations.parameters.route_copy(),
            result: observations.result.route_copy(),
            value_origins: observations.value_origins.clone(),
        };
        assert!(std::ptr::eq(borrowed.pre, &observations.pre));
        assert!(std::ptr::eq(borrowed.post, &observations.post));
        let evaluator_clause = clause;
        let owned_meter_bounds = route::bounds();
        let mut owned_meter = route::root(&owned_meter_bounds);
        let borrowed_meter_bounds = route::bounds();
        let mut borrowed_meter = route::root(&borrowed_meter_bounds);
        let owned_result = fsl_eval::value::evaluate_operation_contract(
            &package,
            evaluator_clause,
            observations,
            &mut owned_meter,
        )
        .expect("original owned contract observations");
        let borrowed_result = fsl_eval::value::evaluate_operation_contract(
            &package,
            evaluator_clause,
            &borrowed,
            &mut borrowed_meter,
        )
        .expect("same native body with original observations borrowed");
        assert!(
            completed_true(&owned_result),
            "actual {:?} native owned result: {owned_result:?}",
            clause.kind()
        );
        assert!(
            completed_true(&borrowed_result),
            "actual {:?} native borrowed result: {borrowed_result:?}",
            clause.kind()
        );
        assert_eq!(owned_result.location, borrowed_result.location);
        assert_eq!(
            owned_meter.admission_count(),
            borrowed_meter.admission_count()
        );
        for kind in [
            LimitKind::IntegerBits,
            LimitKind::DecimalDigits,
            LimitKind::ScaleExpansion,
            LimitKind::TextInputBytes,
            LimitKind::TextScalars,
            LimitKind::NormalizedScalars,
            LimitKind::UnitEdges,
            LimitKind::ValueOccurrences,
            LimitKind::WorkUnits,
            LimitKind::ResultUnits,
            LimitKind::LiveOccurrences,
        ] {
            assert_eq!(owned_meter.consumed(kind), borrowed_meter.consumed(kind));
        }
        assert!(
            completed_true(&evaluate(clause, observations)),
            "original self/peer/result P reaches actual Clock contract"
        );
        let mut missing = observations.clone();
        match clause.kind() {
            OperationClauseKind::Requires => missing.self_population = None,
            OperationClauseKind::Ensures => missing.value_origins.result = Default::default(),
        }
        missing_origin(evaluate(clause, &missing));
        let mut missing = observations.clone();
        missing.value_origins.parameters.clear();
        missing_origin(evaluate(clause, &missing));
    }
}
