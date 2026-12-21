// SPDX-License-Identifier: AGPL-3.0-or-later
//! Simultaneous excesses use the population key, even when source labels
//! and the order of walks would both choose the other population.

use super::*;
use fsl_semantics::model::key::PopulationKey;
use serde_json::{json, Value};

fn two_populations() -> ModelPackageInput {
    let mut doc: Value = serde_json::from_slice(include_bytes!(
        "../../../../cases/catalog-source/relationships.semantic-ir.json"
    ))
    .unwrap();
    let mut person = doc["types"][0].clone();
    person["identity"] = json!(model_key("Person").node);
    person["displayName"] = json!("Person");
    person["relationships"] = json!([]);
    person["fields"][0]["identity"] = json!(model_key("Person/trail").node);
    person["fields"][0]["typeRef"] = person["identity"].clone();
    let mut friend = person["fields"][0].clone();
    friend["identity"] = json!(model_key("Order/friend").node);
    friend["name"] = json!("friend");
    doc["types"][0]["fields"]
        .as_array_mut()
        .unwrap()
        .push(friend);
    doc["types"].as_array_mut().unwrap().push(person);
    let mut people = doc["populations"][0].clone();
    let key = model_key("people");
    people["identity"] = json!(key.node);
    people["displayName"] = json!(key.node);
    people["members"] = json!([model_key("Person").node]);
    people["origin"]["generated"]["generatorIdentity"] = json!(key.node);
    people["origin"]["generated"]["inputIdentities"] = json!([key.node]);
    doc["populations"].as_array_mut().unwrap().push(people);
    pool_with(&[&serde_json::to_vec(&doc).unwrap()])
}

#[test]
#[trace("FR-380-AC-7", "TC-1054")]
fn bounded_walks_choose_the_population_key_before_the_label_or_instant() {
    let case = CASES
        .iter()
        .find(|case| case.name == "relationship-navigation")
        .unwrap();
    let source = format!(
        "{}
bound APeople on M::people [4]
bound ZOrders on M::orders [2]
invariant Both using v on M::Order at current {{
    true or reaches(value(self.friend), value(self.friend), trail)
         or reaches(self, self, next) or reaches(self, self, trail)
}}",
        case.source
    );
    let inputs = two_populations();
    with_checked_emission(
        case.name,
        &source,
        &inputs,
        case.supplies,
        |checked, emission, admitted| {
            let limits = V2ReadLimits::bounded(16_777_216);
            let mut wire: Value = serde_json::from_slice(emission.package().bytes()).unwrap();
            let mut reversed = false;
            for group in wire["checked_term_data"]["clause_population_bounds"]
                .as_array_mut()
                .unwrap()
            {
                let bounds = group["bounds"].as_array_mut().unwrap();
                if bounds.len() == 2 {
                    assert_eq!(bounds[0]["population"], model_key("people").node);
                    assert_eq!(bounds[1]["population"], model_key("orders").node);
                    bounds.reverse();
                    reversed = true;
                }
            }
            assert!(
                reversed,
                "the checker order differs from runtime declaration order"
            );
            let mut evidence = emission.evidence().clone();
            for (identity, document) in &inputs {
                evidence
                    .insert_domain_package_document(
                        identity.as_str(),
                        document.to_json_bytes().into_boxed_slice(),
                    )
                    .unwrap();
            }
            let bytes = serde_json::to_vec(&wire).unwrap();
            let CheckedPackageDispatchResult::AdmittedV2(reordered) =
                read_checked_package(&bytes, limits.for_ir(), &evidence)
            else {
                panic!("the same bounds must admit in reversed carrier order");
            };
            let bounds = fsl_replay_base::test_support::fixture_bounds();
            let storage = fsl_replay_base::test_support::fixture_storage();
            let identities = fsl_package::identity_rows(emission, admitted, bounds, storage)
                .expect("the emitted identity rows fit fixture bounds");
            let equality = fsl_package::equality_witness(emission, admitted, bounds, storage)
                .expect("the emitted equality rows fit fixture bounds");
            let supply = || BareSupply {
                identities: &identities,
                equality: Some(&equality),
            };
            let bare = BarePackage::new(admitted)
                .with_supply(supply(), bounds, storage)
                .unwrap();
            let reverse_bare = BarePackage::new(&reordered)
                .with_supply(supply(), bounds, storage)
                .unwrap();
            let orders = model_key("orders");
            let people = model_key("people");
            let stored = checked.checked().state_clause("Both").unwrap();
            assert_eq!(
                stored
                    .population_bounds()
                    .iter()
                    .map(|b| &b.population)
                    .collect::<Vec<_>>(),
                [&people, &orders]
            );
            let a = reference(checked, "Both", "M::Order", "a");
            let types = checked.checked().scope().types();
            let observed = |n| {
                let fields = vec![("trail", FieldValue::Present(Scalar::Reference(a.clone())))];
                let closure =
                    ObjectClosure::new(types, [(a.clone(), fields)], &[], bounds, storage).unwrap();
                ObjectEnvironment::new(closure).with_population_sizes(BTreeMap::from([
                    (PopulationKey::from_declaration(&orders), n),
                    (PopulationKey::from_declaration(&people), 5),
                ]))
            };
            let mut facts = observations(checked, "Both", &a, &observed(2));
            let mut post = facts.current.clone().unwrap();
            post.environment = observed(3);
            facts.post = Some(post);
            let clause = QualifiedName::unqualified("Both", bounds, storage).unwrap();
            let source = fsl_eval::simulation::test_route::with_ctx(|ctx| {
                checked.evaluate_clause(&clause, &facts, ctx).unwrap()
            });
            let package = fsl_eval::simulation::test_route::with_ctx(|ctx| {
                bare.evaluate_clause(&clause, &facts, ctx).unwrap()
            });
            let reverse = fsl_eval::simulation::test_route::with_ctx(|ctx| {
                reverse_bare.evaluate_clause(&clause, &facts, ctx).unwrap()
            });
            let (term, funded) = fsl_eval::simulation::test_route::with_ctx(|ctx| {
                let bounds = ctx.bounds().clone();
                let storage = ctx.builder().clone();
                fsl_eval::value::evaluate_funded_state_clause(
                    &bare,
                    "Both",
                    &facts,
                    (&bounds, &storage),
                    ctx,
                )
                .unwrap()
            });
            let projection = term.projection();
            let mut links = (0..projection.nodes.len())
                .filter_map(|i| projection.population_bound(i))
                .collect::<Vec<_>>();
            links.sort_unstable();
            assert_eq!(links, [(&orders, 2), (&orders, 2), (&people, 4)]);
            for evaluation in [
                source.evaluation,
                package.evaluation,
                reverse.evaluation,
                funded,
            ] {
                assert!(
                    matches!(&evaluation.outcome,
                        FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(
                            SemanticStop::Refused(filament_exact::Refusal::CardinalityOutOfBound {
                                violation: filament_exact::BoundViolation::AboveMaximum,
                                kind: filament_exact::CollectionKind::Set, count: 3, bound,
                            }),
                        ))) if *bound == filament_exact::CardinalityBound::new(0, 2).unwrap()
                    ),
                    "{:?}",
                    evaluation.outcome
                );
            }
            Ok(())
        },
    )
    .unwrap();
}
