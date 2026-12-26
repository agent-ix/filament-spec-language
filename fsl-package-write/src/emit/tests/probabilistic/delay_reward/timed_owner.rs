// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admitted timed probability owners, without a rebuilt source model.

use super::*;
use filament_checked::model::probabilistic::{Bound, BoundedMeasure, Event, ProbForm};
use filament_contract_model::{NativeJoinLocus, NativeJoinLocusSource};
use filament_exact::{Integer, Rational};
use fsl_package_base::wire_id::WireGraph;
use fsl_package_read::input_preparation::InputPreparation;
use fsl_package_read::{ProbabilityReadFailure, TimedModelNodes};

fn number(value: u64) -> Rational {
    {
        let (b, s) = crate::emit::tests::execution();
        filament_exact::Rational::from_parts(
            &Integer::from(value),
            &filament_exact::Integer::from(1_i64),
            &b,
            &s,
        )
        .expect("a rational")
    }
}

fn assert_policy(error: ProbabilityReadFailure, claim: &OccurrenceKey, keys: &WireGraph) {
    let (bounds, storage) = crate::emit::tests::execution();
    let ProbabilityReadFailure::Policy(policy) = error else {
        panic!("the represented clock claim has an explicit policy: {error:?}")
    };
    let (construct, fact, node) = policy.test_parts();
    assert_eq!(
        construct,
        fsl_semantics::check::TimedConstruct::ClockReadingPredicate
    );
    assert_eq!(fact, "probabilistic-clock-predicate");
    assert_eq!(keys.key(node, &bounds, &storage).unwrap(), *claim.node());
}

fn emitted(claims: &[&str], clocks: bool) -> (Arc<CheckedPackageV2>, Emission) {
    let (document, unit) = timed_claims_source_in("time Config dense unit ms;", claims);
    emitted_models(&unit, &[clock_document(&document, clocks)])
}

#[trace("FR-254-AC-16", "FR-254-AC-17")]
#[test]
fn clock_policy_checks_each_admitted_probability_predicate_position() {
    let clock = "holds(c.alpha >= 3 ms)";
    let plain = "holds(true)";
    let mut declarations = vec!["reward cost on ConfigVersion::attemptUpdate = 1;".to_owned()];
    let mut cases = Vec::new();
    for target in [
        format!("eventually {clock}"),
        format!("always {clock}"),
        format!("{clock} until {plain}"),
        format!("{plain} until {clock}"),
    ] {
        cases.push(("inf", format!("probability >= 0.5 [ {target} ]")));
    }
    cases.extend([
        (
            "inf",
            format!("expected accumulate cost until {clock} <= 2"),
        ),
        ("tm", format!("expected elapsed until {clock} <= 5 ms")),
        ("tm", format!("long_run_fraction {clock} >= 0.5")),
        (
            "tm",
            format!("mean of (fraction {clock} over [0, 5 ms]) >= 0.1"),
        ),
        (
            "tm",
            format!("probability >= 0.5 [ fraction {clock} over [0, 5 ms] >= rational(1, 10) ]"),
        ),
    ]);
    for (measure, bound) in [
        ("steps", "2"),
        ("accumulate cost", "2"),
        ("elapsed", "3 ms"),
    ] {
        for (from, until) in [(clock, plain), (plain, clock)] {
            let measure = format!("{measure} from {from} until {until} within 5 ms");
            cases.push(("tm", format!("probability >= 0.5 [ {measure} <= {bound} ]")));
            cases.push(("tm", format!("quantile 0.5 of ({measure}) <= {bound}")));
        }
    }
    for (index, (profile, body)) in cases.iter().enumerate() {
        declarations.push(format!(
            "probabilistic C{index} using {profile} on Config over (c: Config::ConfigVersion) under Steady on origin {{ {body} }}"
        ));
    }
    let borrowed: Vec<_> = declarations.iter().map(String::as_str).collect();
    let (document, unit) = timed_claims_source_in("time Config dense unit ms;", &borrowed);
    let unit = String::from_utf8(unit).unwrap().replace(
        "model Config =",
        "profile inf = \"filament.temporal.infinite-trace/v1\";\nmodel Config =",
    );
    let (admitted, emission) = emitted_models(unit.as_bytes(), &[clock_document(&document, true)]);
    prepared(&admitted, &emission, |bare, timed, keys, preparation| {
        for (index, _) in cases.iter().enumerate() {
            let selected = occurrence(bare, &format!("C{index}"));
            assert_policy(
                bare.probability_claim_form(&selected, timed, keys, preparation)
                    .unwrap_err(),
                &selected,
                keys,
            );
        }
    });
}

fn clock_document(document: &[u8], clocks: bool) -> Vec<u8> {
    let mut document: Value = serde_json::from_slice(document).unwrap();
    if clocks {
        let clocked = crate::emit::tests::clock_places::clocked_document_with(false);
        let clocked: Value = serde_json::from_slice(&clocked).unwrap();
        let template = clocked["types"][1]["fields"]
            .as_array()
            .unwrap()
            .last()
            .unwrap();
        for name in ["zebra", "alpha"] {
            let mut field = template.clone();
            let identity = format!("ix://example/config-version/ConfigVersion/{name}");
            field["identity"] = json!(identity);
            field["name"] = json!(name);
            field["origin"]["generated"]["generatorIdentity"] = json!(identity);
            field["origin"]["generated"]["inputIdentities"] = json!([identity]);
            document["types"][1]["fields"]
                .as_array_mut()
                .unwrap()
                .push(field);
        }
    }
    wire_bytes(&document).unwrap()
}

fn emitted_models(unit: &[u8], documents: &[Vec<u8>]) -> (Arc<CheckedPackageV2>, Emission) {
    let packages = crate::emit::tests::model_input(documents.iter().map(Vec::as_slice)).unwrap();
    let package = check_linked_prepared(assemble_with_models(unit, &packages).unwrap())
        .unwrap_or_else(|refusals| panic!("the timed claims check: {refusals:?}"));
    let emission = emit_checked(&package).unwrap();
    let mut evidence = read_evidence(&emission);
    for document in documents {
        evidence
            .insert_domain_package_document(package_identity(document), document.as_slice())
            .unwrap();
    }
    (admitted_of(read_with(&emission, &evidence)).0, emission)
}

fn two_models() -> (Arc<CheckedPackageV2>, Emission, Vec<Vec<u8>>) {
    let first = clock_document(
        &crate::emit::tests::timed_source::package_units_document(),
        true,
    );
    // Distinct authored domain documents, with the same type/field/unit display names.
    let second = String::from_utf8(first.clone())
        .unwrap()
        .replace("example/config-version", "example/other-config")
        .into_bytes();
    let documents = vec![first, second];
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile tm = \"filament.temporal.timed/v1\";\n\
         profile t = \"filament.temporal.complete/v1\";\n\
         model Left = {:?}; model Right = {:?};\n\
         dimension Time; unit ms : Time = rational(1, 1);\n\
         unit s : Time = rational(1000, 1) * ms;\n\
         time Left dense unit ms; time Right dense unit s;\n\
         probabilistic LeftHorizon using tm on Left under every scheduler on origin {{ probability >= 0.5 [ steps from holds(true) until holds(true) within 5 ms <= 2 ] }}\n\
         probabilistic RightHorizon using tm on Right under every scheduler on origin {{ probability >= 0.5 [ steps from holds(true) until holds(true) within 5 s <= 2 ] }}\n\
         probabilistic LeftClock using tm on Left over (c: Left::ConfigVersion) under every scheduler on origin {{ expected elapsed until holds(c.alpha >= 3 ms) <= 5 ms }}\n\
         probabilistic RightClock using tm on Right over (c: Right::ConfigVersion) under every scheduler on origin {{ expected elapsed until holds(c.alpha >= 3 s) <= 5 s }}\n",
        package_identity(&documents[0]), package_identity(&documents[1]),
    );
    let (admitted, emission) = emitted_models(unit.as_bytes(), &documents);
    (admitted, emission, documents)
}

fn model_root<'a>(
    bare: &crate::BarePackage<'_>,
    roots: &'a [TimedModelNodes],
    keys: &WireGraph,
    identity: &str,
) -> &'a TimedModelNodes {
    let (bounds, storage) = crate::emit::tests::execution();
    let mut matching = roots.iter().filter(|root| {
        bare.package().resolved_graph().nodes.iter().any(|node| {
            keys.key(&node.node_id, &bounds, &storage).unwrap() == keys.key(&root.model, &bounds, &storage).unwrap()
                && matches!(&node.owner, Some(filament_contract_model::CheckedNodeOwner::Model { identity: owner, .. }) if owner.as_ref() == identity)
        })
    });
    let root = matching.next().expect("the declared timed model");
    assert!(matching.next().is_none());
    root
}

fn assert_pending(failure: ProbabilityReadFailure, expected: &str) {
    let ProbabilityReadFailure::Form(fsl_package_read::BareClauseRefusal::Pending { fact, .. }) =
        failure
    else {
        panic!("the exact pending form: {failure:?}");
    };
    assert_eq!(fact, expected);
}

#[trace("FR-940-AC-39", "FR-230-AC-38")]
#[test]
fn timed_probability_horizons_do_not_borrow_a_foreign_or_ambiguous_time_source() {
    let (bounds, storage) = crate::emit::tests::execution();
    let (admitted, emission, documents) = two_models();
    prepared(&admitted, &emission, |bare, timed, keys, preparation| {
        assert_eq!(timed.len(), 2);
        let left = model_root(bare, timed, keys, &package_identity(&documents[0]));
        let right = model_root(bare, timed, keys, &package_identity(&documents[1]));
        assert_ne!(
            keys.key(&left.model, &bounds, &storage).unwrap(),
            keys.key(&right.model, &bounds, &storage).unwrap()
        );
        assert_ne!(
            keys.key(&left.source.unit, &bounds, &storage).unwrap(),
            keys.key(&right.source.unit, &bounds, &storage).unwrap()
        );
        let mut reversed = timed.to_vec();
        reversed.reverse();
        for roots in [timed, reversed.as_slice()] {
            for (name, expected) in [("LeftHorizon", left), ("RightHorizon", right)] {
                let occurrence = occurrence(bare, name);
                let form = bare
                    .probability_claim_form(&occurrence, roots, keys, preparation)
                    .unwrap();
                assert_eq!(
                    form.time_unit,
                    Some(keys.key(&expected.source.unit, &bounds, &storage).unwrap())
                );
                let (claim, _) = fsl_semantics::check::package_claim(form);
                let ProbForm::Probability {
                    event:
                        Event::Compare {
                            measure:
                                BoundedMeasure::Steps {
                                    within,
                                    timed_within,
                                    ..
                                },
                            bound,
                        },
                    ..
                } = claim.form()
                else {
                    panic!("a steps measure")
                };
                assert_eq!(*within, 0);
                assert_eq!(timed_within.as_ref(), Some(&number(5)));
                assert_eq!(bound, &Bound::AtMost(number(2)));
            }
        }
        let occurrence = occurrence(bare, "LeftHorizon");
        let duplicate = [left.clone(), left.clone()];
        for roots in [std::slice::from_ref(right), duplicate.as_slice(), &[]] {
            assert_pending(
                bare.probability_claim_form(&occurrence, roots, keys, preparation)
                    .unwrap_err(),
                "probabilistic-measure-horizon",
            );
        }
    });
}

#[trace("FR-940-AC-6", "FR-254-AC-16", "FR-230-AC-32")]
#[test]
fn clock_policy_keeps_the_strict_foreign_place_refusal() {
    let (bounds, storage) = crate::emit::tests::execution();
    let (admitted, emission, documents) = two_models();
    prepared(&admitted, &emission, |bare, timed, keys, preparation| {
        let left = model_root(bare, timed, keys, &package_identity(&documents[0]));
        let right = model_root(bare, timed, keys, &package_identity(&documents[1]));
        for name in ["LeftClock", "RightClock"] {
            let occurrence = occurrence(bare, name);
            assert_policy(
                bare.probability_claim_form(&occurrence, timed, keys, preparation)
                    .unwrap_err(),
                &occurrence,
                keys,
            );
        }
        // Deliberately altered offered projections are NOT called admitted wires.
        let mut crossed = timed.to_vec();
        let selected = crossed
            .iter_mut()
            .find(|root| root.model == left.model)
            .unwrap();
        for place in &mut selected.clock_places {
            place.model = right.model.clone();
        }
        let occurrence = occurrence(bare, "LeftClock");
        // Public policy precedes offered projections; the private decoder tests
        // independently retain the foreign-owner rejection.
        assert_policy(
            bare.probability_claim_form(&occurrence, &crossed, keys, preparation)
                .unwrap_err(),
            &occurrence,
            keys,
        );

        // Keep every original member represented and add one genuine foreign place.
        let mut value = wire(&emission);
        let position = |id: &CheckedNodeId| {
            let expected = keys.key(id, &bounds, &storage).unwrap();
            keys.keys().iter().position(|key| key == &expected).unwrap()
        };
        let root_index = position(&left.metadata.node_id);
        let foreign_index = position(&right.clock_places[0].metadata.node_id);
        let mut ordered = bare.package().resolved_graph().nodes.clone();
        let order: Vec<_> = ordered
            .iter()
            .enumerate()
            .map(|(index, node)| (node.node_id.clone(), &keys.keys()[index]))
            .collect();
        let foreign_place = ordered[foreign_index].node_id.clone();
        let root = &mut ordered[root_index];
        let filament_contract_model::CheckedTerm::Aggregate { members, .. } = &mut root.body else {
            panic!("the admitted timed root body")
        };
        let places = members
            .iter_mut()
            .find_map(|member| match member {
                filament_contract_model::CheckedTerm::Binding { name, value, .. }
                    if name.as_ref() == "clock_places" =>
                {
                    Some(value.as_mut())
                }
                _ => None,
            })
            .unwrap();
        let filament_contract_model::CheckedTerm::Aggregate { members, .. } = places else {
            panic!("the admitted clock place list")
        };
        members.push(filament_contract_model::CheckedTerm::reference(
            foreign_place.clone(),
        ));
        root.dependencies.push(foreign_place);
        // Keep the emitter's canonical dependency order before the timed-owner gate.
        root.dependencies.sort_by(|left, right| {
            let key = |id: &CheckedNodeId| order.iter().find(|(node, _)| node == id).unwrap().1;
            key(left).cmp(key(right))
        });
        crate::emit::timed_order::order_timed_aggregates(
            &mut ordered,
            bare.package().source_map(),
            &bounds,
            &storage,
        )
        .unwrap();
        assert!(matches!(
            crate::emit::timed_order::first_out_of_order(
                &ordered,
                bare.package().source_map(),
                &bounds,
                &storage
            ),
            Ok(None)
        ));
        // A declared root retains its identity when its aggregate is reordered.
        assert!(ordered[root_index].declaration.is_some());
        assert_eq!(
            crate::emit::timed_model_node_id(
                &crate::emit::StructuralIds::default(),
                &mut crate::wire_id::StructuralKeys::default(),
                &ordered[root_index],
                &bounds,
                &storage
            )
            .unwrap(),
            ordered[root_index].node_id
        );
        value["semantic_graph"]["nodes"] = serde_json::to_value(ordered).unwrap();
        let mut evidence = read_evidence(&emission);
        for document in &documents {
            evidence
                .insert_domain_package_document(package_identity(document), document.as_slice())
                .unwrap();
        }
        let refused = refusal_summary(read_v2(
            &wire_bytes(&value).unwrap(),
            library(),
            V2ReadLimits::fixture(),
            &evidence,
        ));
        assert_eq!(
            refused,
            (
                "InvalidPackage".to_owned(),
                "Some(TimedNodeReference)".to_owned(),
                format!("/semantic_graph/nodes/{foreign_index}/body/members/0/value")
            )
        );
    });
}

fn prepared<R>(
    admitted: &CheckedPackageV2,
    emission: &Emission,
    check: impl FnOnce(
        &crate::BarePackage<'_>,
        &[TimedModelNodes],
        &WireGraph,
        &mut InputPreparation<'_>,
    ) -> R,
) -> R {
    let (bounds, storage) = crate::emit::tests::execution();
    let identities =
        crate::emit::identity_rows::identity_rows(
            emission,
            admitted,
            &bounds,
            &storage,
        ).unwrap();
    let witness = crate::emit::equality_reader::equality_witness(
        emission,
        admitted,
        &bounds,
        &storage,
    )
        .expect("the original admitted unit witness");
    let equality = crate::ReadEqualityRows::read(
        &witness.to_bytes(admitted, &bounds, &storage).unwrap(),
        admitted,
        &bounds,
        &storage,
    )
    .expect("strictly read equality and source-unit rows");
    let bare = crate::BarePackage::new(admitted)
        .with_supply(
            crate::BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &bounds,
            &storage,
        )
        .unwrap();
    let mut preparation = InputPreparation::new(
        &bounds,
        &storage,
        NativeJoinLocus {
            source: NativeJoinLocusSource::Package,
            form: "timed-model-input",
        },
    );
    let keys = WireGraph::try_of_admitted_package_native(admitted, &mut preparation).unwrap();
    let timed = TimedModelNodes::from_admitted_funded(admitted, &mut preparation).unwrap();
    check(&bare, &timed, &keys, &mut preparation)
}

fn occurrence(bare: &crate::BarePackage<'_>, name: &str) -> OccurrenceKey {
    let (bounds, storage) = crate::emit::tests::execution();
    let selected = crate::AnalysisView::claim_name(bare, name).expect("the admitted claim");
    OccurrenceKey::new(
        bare.node_key(&selected.declaration, &bounds, &storage)
            .unwrap()
            .expect("the selected declaration has a key"),
        {
            let (b, s) = crate::emit::tests::execution();
            filament_exact::Origin::construct(
                {
                    let (b, s) = crate::emit::tests::execution();
                    filament_exact::Role::construct(String::from("claim"), &b, &s).expect("a role")
                },
                selected.occurrence.ordinal,
                &b,
                &s,
            )
            .expect("an origin")
        },
    )
}

#[trace("FR-940-AC-39", "FR-186-AC-12", "FR-186-AC-16", "FR-230-AC-38")]
#[test]
fn timed_probability_horizons_select_the_admitted_model_owner() {
    let (bounds, storage) = crate::emit::tests::execution();
    let (admitted, emission) = emitted(&[
        "unit s : Time = rational(1000, 1) * ms;",
        "reward cost on ConfigVersion::attemptUpdate = 1;",
        "probabilistic Steps using tm on Config under Steady on origin { probability >= 0.5 [ steps from holds(true) until holds(true) within 5 ms <= 2 ] }",
        "probabilistic Seconds using tm on Config under Steady on origin { probability >= 0.5 [ steps from holds(true) until holds(true) within 0.005 s <= 2 ] }",
        "probabilistic Elapsed using tm on Config under Steady on origin { probability >= 0.5 [ elapsed from holds(true) until holds(true) within 5 ms <= 3 ms ] }",
        "probabilistic Accumulate using tm on Config under Steady on origin { probability >= 0.5 [ accumulate cost from holds(true) until holds(true) within 5 ms <= 2 ] }",
        "probabilistic Fraction using tm on Config under Steady on origin { mean of (fraction holds(true) over [0, 5 ms]) >= 0.1 }",
        "probabilistic MeanTime using tm on Config under Steady on origin { expected elapsed until holds(true) <= 3 ms }",
        "probabilistic QuantileElapsed using tm on Config under Steady on origin { quantile 0.5 of (elapsed from holds(true) until holds(true) within 5 ms) <= 3 ms }",
    ], false);
    prepared(&admitted, &emission, |bare, timed, keys, preparation| {
        let [root] = timed else {
            panic!("one timed owner")
        };
        let unit = bare
            .node_key(&root.source.unit, &bounds, &storage)
            .unwrap()
            .expect("the source unit has a key");
        for name in [
            "Steps",
            "Seconds",
            "Elapsed",
            "Accumulate",
            "Fraction",
            "MeanTime",
            "QuantileElapsed",
        ] {
            let occurrence = occurrence(bare, name);
            let form = bare
                .probability_claim_form(&occurrence, timed, keys, preparation)
                .unwrap();
            assert_eq!(form.occurrence, occurrence);
            assert_eq!(form.time_unit.as_ref(), Some(&unit));
            let (claim, _) = fsl_semantics::check::package_claim(form);
            assert_eq!(
                claim.subject().package.identity,
                config_version_unit::PACKAGE_IDENTITY
            );
            match (name, claim.form()) {
                (
                    "Steps" | "Seconds",
                    ProbForm::Probability {
                        event:
                            Event::Compare {
                                measure:
                                    BoundedMeasure::Steps {
                                        within,
                                        timed_within,
                                        ..
                                    },
                                bound,
                            },
                        ..
                    },
                ) => {
                    assert_eq!(*within, 0);
                    assert_eq!(timed_within.as_ref(), Some(&number(5)));
                    assert_eq!(bound, &Bound::AtMost(number(2)));
                }
                (
                    "Elapsed",
                    ProbForm::Probability {
                        event:
                            Event::Compare {
                                measure: BoundedMeasure::Elapsed { within, .. },
                                bound,
                            },
                        ..
                    },
                ) => {
                    assert_eq!(within, &number(5));
                    assert_eq!(bound, &Bound::AtMost(number(3)));
                }
                (
                    "Accumulate",
                    ProbForm::Probability {
                        event:
                            Event::Compare {
                                measure:
                                    BoundedMeasure::Accumulate {
                                        reward,
                                        within,
                                        timed_within,
                                        ..
                                    },
                                bound,
                            },
                        ..
                    },
                ) => {
                    assert_eq!(reward.as_str(), "cost");
                    assert_eq!(*within, 0);
                    assert_eq!(timed_within.as_ref(), Some(&number(5)));
                    assert_eq!(bound, &Bound::AtMost(number(2)));
                }
                ("Fraction", ProbForm::MeanOfFraction { fraction, .. }) => {
                    assert_eq!(fraction.window(), 0);
                    assert_eq!(fraction.timed_window(), Some(&number(5)));
                }
                ("MeanTime", ProbForm::MeanTime { bound, .. }) => {
                    assert_eq!(bound, &Bound::AtMost(number(3)));
                }
                (
                    "QuantileElapsed",
                    ProbForm::Quantile {
                        q,
                        measure: BoundedMeasure::Elapsed { within, .. },
                        threshold,
                    },
                ) => {
                    assert_eq!(q, &{
                        let (b, s) = crate::emit::tests::execution();
                        filament_exact::Rational::from_parts(
                            &Integer::from(1_u64),
                            &Integer::from(2_u64),
                            &b,
                            &s,
                        )
                        .expect("a rational")
                    });
                    assert_eq!(within, &number(5));
                    assert_eq!(threshold, &Bound::AtMost(number(3)));
                }
                _ => panic!("the exact timed form for {name}: {:?}", claim.form()),
            }
        }
    });
}

#[trace("FR-254-AC-16", "FR-254-AC-17")]
#[test]
fn real_package_clock_predicates_are_excluded_by_policy() {
    let claims = [
        "probabilistic Zebra using tm on Config over (c: Config::ConfigVersion) under Steady on origin { expected elapsed until holds(c.zebra >= 3 ms) <= 5 ms }",
        "probabilistic Alpha using tm on Config over (c: Config::ConfigVersion) under Steady on origin { expected elapsed until holds(c.alpha >= 3 ms) <= 5 ms }",
    ];
    let (admitted, emission) = emitted(&claims, true);
    prepared(&admitted, &emission, |bare, timed, keys, preparation| {
        for name in ["Zebra", "Alpha"] {
            let occurrence = occurrence(bare, name);
            assert_policy(
                bare.probability_claim_form(&occurrence, timed, keys, preparation)
                    .unwrap_err(),
                &occurrence,
                keys,
            );
        }
    });
}

#[trace("FR-254-AC-16", "FR-254-AC-17")]
#[test]
fn clock_policy_is_independent_of_an_unused_identity_witness() {
    let (admitted, emission) = emitted(&[
        "probabilistic Clock using tm on Config over (c: Config::ConfigVersion) under Steady on origin { expected elapsed until holds(c.alpha >= 3 ms) <= 5 ms }",
        "probabilistic Plain using tm on Config under Steady on origin { expected elapsed until holds(true) <= 5 ms }",
    ], true);
    prepared(&admitted, &emission, |bare, timed, keys, preparation| {
        let plain = occurrence(bare, "Plain");
        let form = bare
            .probability_claim_form(&plain, timed, keys, preparation)
            .unwrap();
        assert_eq!(form.occurrence, plain);
        assert!(form.time_unit.is_some());
        let (claim, _) = fsl_semantics::check::package_claim(form);
        let ProbForm::MeanTime { bound, until } = claim.form() else {
            panic!("the clock-free sibling has a valid timed form")
        };
        assert_eq!(bound, &Bound::AtMost(number(5)));
        assert!(until.clock_parts().is_none());
        let occurrence = occurrence(bare, "Clock");
        assert_policy(
            bare.probability_claim_form(&occurrence, timed, keys, preparation)
                .unwrap_err(),
            &occurrence,
            keys,
        );
        let without = crate::BarePackage::new(&admitted);
        assert_policy(
            without
                .probability_claim_form(&occurrence, timed, keys, preparation)
                .unwrap_err(),
            &occurrence,
            keys,
        );
    });
}
