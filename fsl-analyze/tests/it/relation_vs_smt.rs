// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-2238: shared concrete tuples agree between EN-1 and FR-315's SMT form.

use filament_exact::Value;
use fsl_analyze::model_check::{
    check_model_relation, ModelRelationCheckRequest, ModelRelationOutcome,
};
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::{ExpansionLimits, ModelSimulationRequest, PopulationUniverse};
use fsl_replay::ModelCheckLimits;
use fsl_replay_base::test_support::{fixture_integer_value, fixture_object_reference};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::observation::DocumentProvision;
use ix_trace_rs::trace;

use crate::counter::UNLIMITED;
use crate::hyper_world::{self, Vault};
use crate::relation_claims_support as relation_claims;

#[trace("TC-604", "FR-179-AC-2")]
#[test]
fn explicit_relation_refutation_matches_the_smt_query_for_its_tuple() {
    let declaration = "relation SameInput using v over \
        (x: V::Vault::step, y: V::Vault::step) { x.i = y.i }";
    let (package, (relation, _), document) =
        relation_claims::package_and_relation(Vault::Secure, declaration);
    let documents = [document.as_slice()];
    let root = crate::route::TestRoot::with_limits(UNLIMITED, &filament_exact::Cancel::new());
    let mut ctx = root.exec();
    let packages = fsl_model_intake::package_input(documents, ctx.bounds(), ctx.builder())
        .expect("the package input admits");
    let mut snapshots = DocumentProvision::default();
    let initial = vec![
        hyper_world::snapshot(&mut snapshots, "zero", &[("v", (0, 0))], None, None),
        hyper_world::snapshot(&mut snapshots, "one", &[("v", (1, 0))], None, None),
    ];
    let subject = ModelSubject {
        simulation: ModelSimulationRequest {
            input: fsl_eval::simulation::model::ModelCheckInput::source(&package),
            packages: &packages,
            snapshots: &snapshots,
            initial,
            universes: vec![PopulationUniverse {
                population: hyper_world::key("vaults"),
                keys: vec!["v".to_owned()],
            }],
            limits: fsl_eval::simulation::model::SubjectRunLimits {
                normalization: ModelNormalizationLimits::default(),
                observation: fsl_semantics::model::observation::ObservationLimits::default(),
                expansion: ExpansionLimits {
                    max_candidates: 1_000_000,
                },

                emit: fsl_package::EmitLimits::fixture(),
            },
        },
        proof_bounds: Vec::new(),
    };
    let outcome = check_model_relation(
        ModelRelationCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            relation: &relation,
            package: &package,
            subjects: vec![ModelSubject {
                simulation: subject.simulation.clone(),
                proof_bounds: Vec::new(),
            }],
            limits: ModelCheckLimits::default(),
            max_depth: None,
        },
        &mut ctx,
    )
    .expect("the explicit relation is admitted");
    let ModelRelationOutcome::Refuted { counterexample, .. } = outcome else {
        panic!("the relation finds unequal inputs: {outcome:?}");
    };

    let mut arguments = Vec::new();
    let (_, receiver_type) = &relation.parameters()[0];
    let filament_exact::ValueType::Reference(receiver_type) = receiver_type else {
        panic!("the relation's receiver parameter is a reference");
    };
    let receiver = fixture_object_reference(
        crate::fixture_ids::universe_id("relation-smt"),
        receiver_type.clone(),
        "v",
    );
    for (trace, execution) in counterexample.traces.iter().zip(relation.executions()) {
        let variable = execution.alias();
        let Some(fsl_replay::HyperStep::Model(step)) = trace.steps.last() else {
            panic!("each relation trace ends with a transition");
        };
        arguments.push(Value::Reference(receiver.clone()));
        let (_, argument_type) = &relation.parameters()[arguments.len()];
        let value: serde_json::Value = serde_json::from_str(&step.transition.arguments()[0])
            .expect("the canonical integer argument parses");
        let integer = value["value"]
            .as_str()
            .expect("integer wire value is a decimal string")
            .parse::<i64>()
            .expect("fixture integer fits i64");
        let argument = Value::Integer(fixture_integer_value(i128::from(integer)));
        assert!(argument_type
            .admits(&argument, ctx.bounds(), ctx.builder())
            .expect("the fixture argument fits"));
        arguments.push(argument);
        assert!(trace.variable == *variable);
    }
    let query = fsl_eval::smt::encode_relation_tuple(&relation, &subject, &arguments, &mut ctx)
        .expect("the relation tuple is in the FR-315 encoding fragment");
    let query = String::from_utf8(query).expect("the SMT query is UTF-8");
    assert!(
        query.contains("(assert (not (= 0 1)))"),
        "the false tuple has a satisfiable refutation query: {query}"
    );
}
