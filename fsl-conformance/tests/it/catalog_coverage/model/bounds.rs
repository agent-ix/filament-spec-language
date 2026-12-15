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
    with_domain(case, &source, &two_populations(), |checked, bare| {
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
        let fields = vec![("trail", FieldValue::Present(Scalar::Reference(a.clone())))];
        let closure = ObjectClosure::new(types, [(a.clone(), fields)], &[]).unwrap();
        let observed = |n| {
            ObjectEnvironment::new(closure.clone()).with_population_sizes(BTreeMap::from([
                (PopulationKey::from_declaration(&orders), n),
                (PopulationKey::from_declaration(&people), 5),
            ]))
        };
        let mut facts = observations(checked, "Both", &a, &observed(2));
        let mut post = facts.current.clone().unwrap();
        post.environment = observed(3);
        facts.post = Some(post);
        let clause = QualifiedName::unqualified("Both").unwrap();
        let mut source_meter = Meter::new(SCALAR_LIMITS_UNLIMITED);
        let mut package_meter = Meter::new(SCALAR_LIMITS_UNLIMITED);
        let mut funded_meter = Meter::new(SCALAR_LIMITS_UNLIMITED);
        let source = checked
            .evaluate_clause(&clause, &facts, &mut source_meter)
            .unwrap();
        let package = bare
            .evaluate_clause(&clause, &facts, &mut package_meter)
            .unwrap();
        let owner = fsl_foundation::budget::DiagnosticBudget::new(
            1_000_000,
            SCALAR_LIMITS_UNLIMITED,
            &filament_exact::Cancel::new(),
        );
        let (term, funded) = fsl_eval::value::evaluate_funded_state_clause(
            bare,
            "Both",
            &facts,
            &owner,
            &mut funded_meter,
        )
        .unwrap();
        let projection = term.projection();
        let mut links = (0..projection.nodes.len())
            .filter_map(|i| projection.population_bound(i))
            .collect::<Vec<_>>();
        links.sort_unstable();
        assert_eq!(links, [(&orders, 2), (&orders, 2), (&people, 4)]);
        for (evaluation, meter) in [
            (source.evaluation, source_meter),
            (package.evaluation, package_meter),
            (funded, funded_meter),
        ] {
            assert!(
                matches!(&evaluation.outcome,
                    FamilyOutcome::Evaluated(Outcome::Refused(filament_exact::Refusal::CardinalityOutOfBound {
                        violation: filament_exact::BoundViolation::AboveMaximum,
                        kind: filament_exact::CollectionKind::Set, count: 3, bound,
                    })) if *bound == filament_exact::CardinalityBound::new(0, 2).unwrap()
                ),
                "{:?}",
                evaluation.outcome
            );
            assert!(meter.admitted_charges().is_empty());
        }
    });
}
