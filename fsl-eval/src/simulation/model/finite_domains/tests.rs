// SPDX-License-Identifier: AGPL-3.0-or-later

use filament_exact::{Bounds, Cancel, CancelCause};
use fsl_foundation::stop_record::StopCause;
use ix_trace_rs::trace;
use serde_json::{json, Value as Json};

use super::*;
use crate::simulation::model::{ModelCheckInput, PopulationUniverse};
use crate::simulation::sampled::world::{Model, Operation, World, BOOLEAN};
use crate::simulation::test_route;

#[test]
#[trace("FR-1097-AC-30")]
fn finite_domain_loan_preserves_checked_fields_actions_and_ranks() {
    let model = Model {
        package: "test/finite-domain-order",
        object: "Cell",
        population: "cells",
        key: "m",
        integers: vec![("Small", -2, 0)],
        fields: vec![
            ("mark", BOOLEAN.into()),
            ("rank", "ix://test/finite-domain-order/Small".into()),
            ("text", "ix://filament/native/String".into()),
        ],
        operations: vec![
            Operation {
                name: "update",
                parameters: vec![
                    ("zeta", "ix://test/finite-domain-order/Small".into()),
                    ("alpha", BOOLEAN.into()),
                    ("target", "ix://test/finite-domain-order/Cell".into()),
                ],
                modifies: vec!["mark"],
            },
            Operation {
                name: "create",
                parameters: Vec::new(),
                modifies: Vec::new(),
            },
        ],
        body: "invariant Live using v on M::Cell at current { true }".into(),
        initial: json!({
            "mark": {"absent": {}},
            "rank": {"integer": "0"},
            "text": {"kind": "string", "text": "memo"},
        }),
    };
    let fixture = World::with_population(&model, &[], |document| {
        let cell = &mut document["types"][1];
        cell["fields"][0]["presence"] = json!("optional");
        cell["operations"][0]["returns"] = json!({
            "typeRef": model.ident("Small"), "nullable": false,
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true}
        });
        cell["operations"][1]["frame"]["creates"] = json!([model.ident("Cell")]);
    })
    .with_universe_keys(&["z", "m", "a"]);

    let exercise = |system: ModelSystem<'_>| {
        test_route::with_ctx(|eval| {
            let domains = system.finite_domains(eval).unwrap();
            let ranks = domains.prepare_ranks(eval).unwrap();
            let populations: Vec<_> = domains.populations().collect();
            let [cells] = populations.as_slice() else {
                panic!("one population was admitted");
            };
            assert_eq!(
                receiver_keys(ranks.receivers(*cells).unwrap()),
                ["a", "m", "z"],
            );

            let cell = domains
                .types()
                .find(|ty| ty.declaration().node == model.ident("Cell"))
                .unwrap();
            let fields: Vec<_> = cell.fields().collect();
            assert_eq!(
                fields
                    .iter()
                    .map(|(field, _)| field.name.as_str())
                    .collect::<Vec<_>>(),
                ["mark", "rank", "text"],
            );
            assert!(fields[0].1.allows_absence());
            assert!(!fields[1].1.allows_absence());
            assert_boolean_order(&ranks, fields[0].1, eval);
            assert_integer_order(&ranks, fields[1].1, eval);
            assert!(matches!(
                ranks.rank(fields[2].1, eval).unwrap(),
                FiniteValueDomain::Unavailable(FiniteDomainUnavailable::NoCheckedDomain)
            ));

            let actions: Vec<_> = cell.actions().collect();
            let [create, update] = actions.as_slice() else {
                panic!("two actions were bound");
            };
            assert_eq!(
                create.binding().operation().node,
                model.ident("Cell/create")
            );
            assert_eq!(
                update.binding().operation().node,
                model.ident("Cell/update")
            );
            let expected = system.bound_actions(cell.effective()).unwrap();
            assert!(actions
                .iter()
                .map(|action| action.binding().declaration())
                .zip(expected.map(BoundActionRef::declaration))
                .all(|(loan, bound)| std::ptr::eq(loan, bound)));
            let arguments: Vec<_> = update.arguments().collect();
            assert_eq!(
                arguments.iter().map(|(name, _)| *name).collect::<Vec<_>>(),
                ["zeta", "alpha", "target"],
            );
            assert_integer_order(&ranks, arguments[0].1, eval);
            assert_boolean_order(&ranks, arguments[1].1, eval);
            let target = ranked(&ranks, arguments[2].1, eval);
            assert_eq!(target.len(), 3);
            let keys: Vec<_> = (0..target.len())
                .map(|index| match target.nth(index, eval).unwrap().unwrap() {
                    Value::Reference(reference) => reference.object().as_str().to_owned(),
                    _ => panic!("expected a model reference"),
                })
                .collect();
            assert_eq!(keys, ["a", "m", "z"]);
            assert_integer_order(&ranks, update.result().unwrap(), eval);
            assert!(create.result().is_none());

            let choices: Vec<_> = update
                .choices()
                .fields(cell, eval)
                .unwrap()
                .unwrap()
                .collect();
            let [(field, mark)] = choices.as_slice() else {
                panic!("the frame grants a write to mark only");
            };
            assert_eq!(field.name, "mark");
            assert!(mark.allows_absence());
            assert_boolean_order(&ranks, *mark, eval);
            let creations: Vec<_> = create
                .choices()
                .fields(cell, eval)
                .unwrap()
                .unwrap()
                .collect();
            assert!(creations
                .iter()
                .map(|(field, _)| &field.key)
                .eq(fields.iter().map(|(field, _)| &field.key)));
        });
    };

    exercise(fixture.system());
    fixture.with_package_system(exercise);
}

#[test]
#[trace("FR-1097-AC-30")]
fn finite_domain_loan_distinguishes_empty_incomplete_foreign_and_cancelled() {
    let model = Model {
        package: "test/finite-domain-coverage",
        object: "Cell",
        population: "cells",
        key: "a",
        integers: Vec::new(),
        fields: vec![("mark", BOOLEAN.into())],
        operations: vec![Operation {
            name: "read",
            parameters: vec![
                ("known", "ix://test/finite-domain-coverage/Cell".into()),
                ("empty", "ix://test/finite-domain-coverage/Dormant".into()),
                ("maybe", "ix://test/finite-domain-coverage/Dormant".into()),
                (
                    "maybe_known",
                    "ix://test/finite-domain-coverage/Cell".into(),
                ),
            ],
            modifies: Vec::new(),
        }],
        body: "invariant Live using v on M::Cell at current { true }".into(),
        initial: json!({"mark": {"boolean": false}}),
    };
    let fixture = World::with_population(&model, &[], |document| {
        for index in [2, 3] {
            let parameter = &mut document["types"][0]["operations"][0]["params"][index];
            parameter["presence"] = json!("optional");
            parameter["nullable"] = json!(true);
        }
        let mut dormant = document["types"][0].clone();
        set_identity(&mut dormant, &model.ident("Dormant"));
        dormant["fields"] = json!([]);
        dormant["operations"] = json!([]);
        document["types"].as_array_mut().unwrap().push(dormant);
        for (name, member) in [("spare", "Dormant"), ("unbounded", "Cell")] {
            let mut population = document["populations"][0].clone();
            set_identity(&mut population, &model.ident(name));
            population["members"] = json!([model.ident(member)]);
            document["populations"]
                .as_array_mut()
                .unwrap()
                .push(population);
        }
    });
    let mut request = fixture.request_input(ModelCheckInput::source(&fixture.package), 1_000);
    let document = request.initial[0].clone();
    let mut snapshots = request.snapshots.clone();
    let mut snapshot: Json = serde_json::from_slice(&snapshots[&document]).unwrap();
    for name in ["spare", "unbounded"] {
        snapshot["populations"].as_array_mut().unwrap().push(json!({
            "population": model.ident(name), "complete": true, "objects": [],
        }));
    }
    snapshots.insert(document, serde_json::to_vec(&snapshot).unwrap());
    request.snapshots = &snapshots;
    request.universes.push(empty_universe(&model, "spare"));
    let incomplete = test_route::with_ctx(|eval| ModelSystem::new(request.clone(), eval)).unwrap();
    request.universes.push(empty_universe(&model, "unbounded"));
    let complete = test_route::with_ctx(|eval| ModelSystem::new(request.clone(), eval)).unwrap();
    let foreign = test_route::with_ctx(|eval| ModelSystem::new(request, eval)).unwrap();

    test_route::with_ctx(|eval| {
        assert!(incomplete.native_packed_layout(eval).unwrap().is_none());
        let domains = incomplete.finite_domains(eval).unwrap();
        let complete_domains = complete.finite_domains(eval).unwrap();
        let ranks = domains.prepare_ranks(eval).unwrap();
        let complete_ranks = complete_domains.prepare_ranks(eval).unwrap();
        let foreign_domains = foreign.finite_domains(eval).unwrap();

        assert_eq!(
            receiver_keys(
                ranks
                    .receivers(population(domains, &model.ident("cells")))
                    .unwrap()
            ),
            ["a"]
        );
        assert!(ranks
            .receivers(population(domains, &model.ident("spare")))
            .unwrap()
            .is_empty());
        assert!(matches!(
            ranks.receivers(population(domains, &model.ident("unbounded"))),
            Err(FiniteDomainUnavailable::UnboundedPopulation)
        ));
        assert!(matches!(
            complete_ranks.receivers(population(foreign_domains, &model.ident("cells"))),
            Err(FiniteDomainUnavailable::ForeignOwner)
        ));

        let cell = model.ident("Cell");
        let incomplete_cell = object_type(domains, &cell);
        let complete_cell = object_type(complete_domains, &cell);
        let foreign_cell = object_type(foreign_domains, &cell);
        assert_eq!(
            object_type(complete_domains, &model.ident("Dormant"))
                .actions()
                .count(),
            0
        );
        let incomplete_action = incomplete_cell.actions().next().unwrap();
        let complete_action = complete_cell.actions().next().unwrap();
        let mut arguments = incomplete_action.arguments();
        let (_, known) = arguments.next().unwrap();
        assert!(matches!(
            ranks.rank(known, eval).unwrap(),
            FiniteValueDomain::Unavailable(FiniteDomainUnavailable::ReceiverUniverse)
        ));
        let (_, incomplete_empty) = arguments.next().unwrap();
        let (_, complete_empty) = complete_action.arguments().nth(1).unwrap();
        let empty = ranked(&ranks, incomplete_empty, eval);
        assert!(empty.is_empty());
        assert!(empty.nth(0, eval).unwrap().is_none());
        assert!(ranked(&complete_ranks, complete_empty, eval).is_empty());
        let (_, maybe) = arguments.next().unwrap();
        let maybe = ranked(&ranks, maybe, eval);
        assert_eq!(maybe.len(), 1);
        assert!(matches!(
            maybe.nth(0, eval).unwrap(),
            Some(Value::Option(value)) if value.payload().is_none()
        ));
        let (_, maybe_known) = arguments.next().unwrap();
        assert!(matches!(
            ranks.rank(maybe_known, eval).unwrap(),
            FiniteValueDomain::Unavailable(FiniteDomainUnavailable::ReceiverUniverse)
        ));
        assert!(matches!(
            complete_ranks
                .rank(foreign_cell.fields().next().unwrap().1, eval)
                .unwrap(),
            FiniteValueDomain::Unavailable(FiniteDomainUnavailable::ForeignOwner)
        ));
        assert!(matches!(
            complete_action
                .choices()
                .fields(foreign_cell, eval)
                .unwrap(),
            Err(FiniteDomainUnavailable::ForeignOwner)
        ));
        let (_, mark) = incomplete_cell.fields().next().unwrap();
        assert_boolean_order(&ranks, mark, eval);

        let cancel = Cancel::new();
        cancel.cancel(CancelCause::Deadline);
        let bounds = Bounds::new(test_route::limits(), cancel);
        let cancelled = test_route::root(&bounds);
        assert!(matches!(
            incomplete.finite_domains(&cancelled),
            Err(Stop::Cancelled {
                cause: CancelCause::Deadline
            })
        ));
        assert!(matches!(
            domains.prepare_ranks(&cancelled),
            Err(ExpansionFailure::Stopped(record)) if record.cause == StopCause::Deadline
        ));
        assert!(matches!(
            ranks.rank(mark, &cancelled),
            Err(ModelKeyExpansionError::Expansion(ExpansionFailure::Stopped(record)))
                if record.cause == StopCause::Deadline
        ));
        assert!(matches!(
            empty.nth(0, &cancelled),
            Err(ModelKeyExpansionError::Expansion(ExpansionFailure::Stopped(record)))
                if record.cause == StopCause::Deadline
        ));
    });
}

fn population<'model>(
    domains: FiniteDomainsRef<'model>,
    name: &str,
) -> FinitePopulationRef<'model> {
    domains
        .populations()
        .find(|pop| pop.declaration().key.node == name)
        .unwrap()
}

fn object_type<'model>(domains: FiniteDomainsRef<'model>, name: &str) -> FiniteTypeRef<'model> {
    domains
        .types()
        .find(|ty| ty.declaration().node == name)
        .unwrap()
}

fn set_identity(node: &mut Json, identity: &str) {
    node["identity"] = json!(identity);
    node["displayName"] = json!(identity);
    node["origin"]["generated"]["generatorIdentity"] = json!(identity);
    node["origin"]["generated"]["inputIdentities"] = json!([identity]);
}

fn empty_universe(model: &Model, name: &str) -> PopulationUniverse {
    PopulationUniverse {
        population: DeclarationKey {
            package: model.package.into(),
            node: model.ident(name),
        },
        keys: Vec::new(),
    }
}

fn receiver_keys(references: &[ObjectReference]) -> Vec<&str> {
    references
        .iter()
        .map(|value| value.object().as_str())
        .collect()
}

fn ranked<'model>(
    ranks: &FiniteDomainRanks<'model>,
    descriptor: FiniteDomainRef<'model>,
    eval: &EvalContext<'_>,
) -> FiniteValueRanks<'model> {
    match ranks.rank(descriptor, eval).unwrap() {
        FiniteValueDomain::Ranked(ranks) => ranks,
        FiniteValueDomain::Unavailable(reason) => {
            panic!("expected a complete value domain: {reason:?}")
        }
    }
}

fn assert_boolean_order<'model>(
    ranks: &FiniteDomainRanks<'model>,
    descriptor: FiniteDomainRef<'model>,
    eval: &EvalContext<'_>,
) {
    let domain = ranked(ranks, descriptor, eval);
    assert_eq!(domain.len(), 2);
    assert!(matches!(
        domain.nth(0, eval).unwrap(),
        Some(Value::Boolean(false))
    ));
    assert!(matches!(
        domain.nth(1, eval).unwrap(),
        Some(Value::Boolean(true))
    ));
    assert!(domain.nth(2, eval).unwrap().is_none());
}

fn assert_integer_order<'model>(
    ranks: &FiniteDomainRanks<'model>,
    descriptor: FiniteDomainRef<'model>,
    eval: &EvalContext<'_>,
) {
    let domain = ranked(ranks, descriptor, eval);
    assert_eq!(domain.len(), 3);
    let integers: Vec<_> = (0..domain.len())
        .map(|index| match domain.nth(index, eval).unwrap().unwrap() {
            Value::Integer(value) => value.to_i128().unwrap(),
            _ => panic!("expected an admitted integer"),
        })
        .collect();
    assert_eq!(integers, [-2, -1, 0]);
}
