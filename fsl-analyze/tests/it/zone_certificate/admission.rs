// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent scope and recurrent-progress obligations.

use super::*;
use crate::route::TestRoot;
use fsl_eval::simulation::model::{TimedVacuity, DEFAULT_MAX_CLOCKS};
use fsl_replay::{CertifiedItem, DivergenceWitness, ZoneCertificateRequest};

pub(crate) fn bounded_ping(guard_expires: bool) -> World {
    let invariant = if guard_expires {
        ""
    } else {
        "time invariant Bounded when { true } { self.x <= 1 ms }\n"
    };
    let guard = if guard_expires {
        "self.x < 1 ms and self.y > 0 ms"
    } else {
        "self.y > 0 ms"
    };
    quiet(&["x", "y"], &[("ping", &["y"]), ("go", &["phase"]), ("tock", &["phase", "x", "y"])], "", DENSE, &format!(
        "pre Ping using v on M::Call::ping {{ self.phase = 0 and {guard} }}\n\
         post Pinged using v on M::Call::ping {{ self.y = 0 ms }}\n\
         pre Go using v on M::Call::go {{ self.phase = 0 }}\n\
         post Gone using v on M::Call::go {{ self.phase = 1 }}\n\
         pre Tock using v on M::Call::tock {{ self.phase = 1 and self.x >= 1 ms }}\n\
         post Tocked using v on M::Call::tock {{ self.phase = 0 and self.x = 0 ms and self.y = 0 ms }}\n{invariant}"
    ))
}

fn ping_witness(certificate: &Certificate) -> (DivergenceWitness, usize) {
    let ping = certificate
        .edges
        .iter()
        .position(|edge| {
            edge.from == edge.to
                && edge
                    .transition
                    .as_ref()
                    .is_some_and(|step| step.operation().contains("Call/ping\""))
        })
        .expect("a ping self-loop");
    let start = certificate.initials[0];
    let goal = certificate.edges[ping].from;
    let mut paths = std::collections::BTreeMap::from([(start, Vec::new())]);
    let mut queue = std::collections::VecDeque::from([start]);
    while let Some(node) = queue.pop_front() {
        for (index, edge) in certificate.edges.iter().enumerate() {
            if edge.from == node && !paths.contains_key(&edge.to) {
                let mut path = paths[&node].clone();
                path.push(index);
                paths.insert(edge.to, path);
                queue.push_back(edge.to);
            }
        }
    }
    (
        DivergenceWitness {
            start,
            path: paths.remove(&goal).expect("reachable ping"),
            target: DivergentTarget::Cycle(vec![ping]),
        },
        goal,
    )
}

#[trace("FR-245-AC-2", "FR-245-AC-7")]
#[test]
fn a_bounded_total_time_cycle_is_not_an_admitted_divergent_witness() {
    for expires in [false, true] {
        let world = bounded_ping(expires);
        let mut certificate = proved(claim(&world, ZoneCheckLimits::default(), &Cancel::new()));
        assert_verdict(
            &verdict(&world, &certificate),
            &ZoneCertificateVerdict::Accepted,
        );
        let (witness, endpoint) = ping_witness(&certificate);
        certificate.admitted = Some(witness);
        assert_verdict(
            &verdict(&world, &certificate),
            &rejected(
                CertificateRule::WitnessFails,
                CertificateLocus::ZoneNode {
                    node: endpoint as u64,
                },
            ),
        );
    }
}

#[trace("FR-245-AC-2", "FSpec-FR-418-AC-5")]
#[test]
fn a_node_divergence_witness_must_repeat_its_named_cycle_with_unbounded_time() {
    let world = bounded_ping(false);
    let mut certificate = proved(crate::zone_search::time_lock_item(&world));
    let check = |certificate: &Certificate| {
        let native = fsl_replay::read_stored_certificate(certificate, &TestRoot::new().exec())
            .expect("native zones");
        fsl_replay::check_zone_certificate(
            ZoneCertificateRequest {
                identity: world.system().identity_limits(),
                subject: fsl_replay::checked_subject(&world.request(), Vec::new()).unwrap(),
                package_provision: Ok(None),
                model: "M",
                max_clocks: DEFAULT_MAX_CLOCKS,
                item: CertifiedItem::TimeLockFreedom,
            },
            &native.obligation,
            &native,
            CertificateCheckLimits::default(),
            &mut TestRoot::new().exec(),
        )
        .expect("a valid subject")
    };
    assert_verdict(&check(&certificate), &ZoneCertificateVerdict::Accepted);
    let (mut witness, endpoint) = ping_witness(&certificate);
    let reporting = certificate
        .nodes
        .iter()
        .enumerate()
        .find_map(|(node, _)| (node != endpoint).then_some(node))
        .expect("another reporting node");
    let mut paths = std::collections::BTreeMap::from([(reporting, Vec::new())]);
    let mut queue = std::collections::VecDeque::from([reporting]);
    while let Some(node) = queue.pop_front() {
        for (index, edge) in certificate.edges.iter().enumerate() {
            if edge.from == node && !paths.contains_key(&edge.to) {
                let mut path = paths[&node].clone();
                path.push(index);
                paths.insert(edge.to, path);
                queue.push_back(edge.to);
            }
        }
    }
    witness.start = reporting;
    witness.path = paths
        .remove(&endpoint)
        .expect("reporting node reaches ping");
    assert_ne!(
        reporting, endpoint,
        "the failure is at the reporting node, not the path endpoint"
    );
    certificate.divergence.as_mut().expect("node witnesses")[reporting] = witness;
    assert_verdict(
        &check(&certificate),
        &rejected(
            CertificateRule::WitnessFails,
            CertificateLocus::ZoneNode {
                node: reporting as u64,
            },
        ),
    );
}

#[trace("FR-245-AC-2")]
#[test]
fn several_short_whole_laps_can_accumulate_recurrent_progress() {
    let world = short_laps();
    let certificate = proved(claim(&world, ZoneCheckLimits::default(), &Cancel::new()));
    assert_verdict(
        &verdict(&world, &certificate),
        &ZoneCertificateVerdict::Accepted,
    );
}

pub(crate) fn short_laps() -> World {
    quiet(
        &["x"],
        &[("ping", &["x"])],
        "",
        DENSE,
        "pre Ping using v on M::Call::ping { self.x > 0 ms }\n\
         post Pinged using v on M::Call::ping { self.x = 0 ms }\n\
         time invariant Short when { true } { self.x < 1 ms }\n",
    )
}

pub(crate) fn graph_world() -> World {
    quiet(
        &[],
        &[],
        "",
        DENSE,
        "possible P using v { true }\n\
         always possible A using v { true }\n\
         unique path U using v from (true) to (true);\n\
         possible PO using v over (c: M::Call) { c.phase = 0 }\n\
         always possible AO using v over (c: M::Call) { c.phase = 0 }\n\
         unique path UO using v over (c: M::Call) from (true) to (c.phase = 0);\n",
    )
}

/// A bounded retention stop returns the same accepted completion and request
/// binding to its caller.
#[trace("FR-289-AC-3", "FR-1051-AC-43", "FSpec-FR-331-AC-87")]
#[test]
fn timed_graph_completion_preserves_original_on_bounded_retention_stop() {
    use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};
    use fsl_replay::{StateGraphMethod, TimedReplay};

    let world = graph_world();
    let graph_claim = world
        .package
        .checked()
        .state_graph_claims()
        .iter()
        .find(|claim| claim.name() == "A")
        .expect("the actual always-possible claim");
    let mut stored = proved(claim(&world, ZoneCheckLimits::default(), &Cancel::new()));
    stored.obligation.kind =
        ObligationKind::StateGraphAuthored(graph_claim.occurrence().unwrap().clone());
    stored.admitted = None;
    stored.state_graph = Some(fsl_replay::StateGraphPart {
        form: fsl_replay::StateGraphCertificateForm::AlwaysPossible,
        ef_nodes: (0..stored.nodes.len()).collect(),
    });
    let native = fsl_replay::read_stored_certificate(&stored, &TestRoot::new().exec())
        .expect("the original native zones");
    let cancel = Cancel::new();
    let completed = || {
        fsl_replay::check_state_graph_certificate(
            ZoneCertificateRequest {
                identity: world.system().identity_limits(),
                subject: fsl_replay::checked_subject(&world.request(), Vec::new())
                    .expect("the original subject"),
                package_provision: Ok(None),
                model: "M",
                max_clocks: DEFAULT_MAX_CLOCKS,
                item: CertifiedItem::StateGraph {
                    claim: graph_claim,
                    over: None,
                },
            },
            &native.obligation,
            &native,
            CertificateCheckLimits::default(),
            &mut TestRoot::with_cancel(&cancel).exec(),
        )
        .expect("the real checker completes")
    };
    let method = StateGraphMethod {
        limits: fsl_replay::ModelCheckLimits::default(),
        max_depth: None,
        seed: 0,
        state_constraint: false,
    };
    let reading = TimedReplay {
        model: "M".to_owned(),
        exploration: fsl_eval::simulation::ExplorationLimits::default(),
        max_clocks: DEFAULT_MAX_CLOCKS,
        digital: false,
    };

    let successful_root = TestRoot::with_cancel(&cancel);
    let mut successful_exec = successful_root.exec();
    let mut successful_output = OutputAdmission::new(OutputAdmissionLimits {
        projected_nodes: 10_000,
    });
    let (record, accepted) =
        fsl_replay::settle::model_check::graph_settle::settle_timed_graph_completion(
            completed(),
            &method,
            1,
            &reading,
            None,
            &mut successful_exec,
            &mut successful_output,
        )
        .expect("bounded retention succeeds with fixture storage");
    assert!(matches!(
        record
            .expect("the actual holding result")
            .value()
            .native_value(),
        fsl_replay::TerminalValue::Proved {
            basis: fsl_replay::ProofBasis::ZoneCertified,
            certification: fsl_replay::Certification::Certified,
        }
    ));
    assert!(matches!(accepted.verdict(), ZoneCertificateVerdict::Accepted));

    let original = completed();
    let original_initial = original.request().subject.binding.initial.as_ptr();
    let root = TestRoot::with_cancel(&cancel);
    let mut storage = crate::route::storage();
    storage.builder_bytes = 0;
    let mut exec = fsl_replay_spine::route::route_ctx(root.bounds(), storage);
    let mut output = OutputAdmission::new(OutputAdmissionLimits {
        projected_nodes: 10_000,
    });
    let Err(failure) =
        fsl_replay::settle::model_check::graph_settle::settle_timed_graph_completion(
            original,
            &method,
            1,
            &reading,
            None,
            &mut exec,
            &mut output,
        )
    else {
        panic!("the bounded transfer-context retention stops");
    };
    let (returned, refusal) = *failure;
    assert!(matches!(
        refusal,
        fsl_replay::ReplayRefusal::ValueMaterialization(
            filament_exact::Stop::Physical(
                filament_exact::PhysicalStop::WorkspaceLimit {
                    class: filament_exact::StorageClass::Builder,
                    bound: 0,
                    ..
                }
            )
        )
    ), "the builder storage stop is preserved: {refusal:?}");
    assert_eq!(
        returned.request().subject.binding.initial.as_ptr(),
        original_initial
    );
    assert!(matches!(
        returned.verdict(),
        ZoneCertificateVerdict::Accepted
    ));

    let stop = filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, 0)
        .reserve(filament_exact::length_amount(1))
        .map(|_| ())
        .expect_err("the prior builder storage stop");
    let original = completed();
    let original_initial = original.request().subject.binding.initial.as_ptr();
    let prior_root = TestRoot::with_cancel(&cancel);
    let mut prior_exec = prior_root.exec();
    let mut prior_output = OutputAdmission::new(OutputAdmissionLimits {
        projected_nodes: 10_000,
    });
    let Err(prior_failure) =
        fsl_replay::settle::model_check::graph_settle::settle_timed_graph_completion(
            original,
            &method,
            1,
            &reading,
            Some(Err(fsl_replay::ReplayRefusal::ValueMaterialization(
                stop,
            ))),
            &mut prior_exec,
            &mut prior_output,
        )
    else {
        panic!("the prior replay stop must be returned");
    };
    let (returned, refusal) = *prior_failure;
    assert!(matches!(
        refusal,
        fsl_replay::ReplayRefusal::ValueMaterialization(
            filament_exact::Stop::Physical(
                filament_exact::PhysicalStop::WorkspaceLimit {
                    class: filament_exact::StorageClass::Builder,
                    bound: 0,
                    ..
                }
            )
        )
    ), "the original replay stop is preserved: {refusal:?}");
    assert_eq!(
        returned.request().subject.binding.initial.as_ptr(),
        original_initial
    );
    assert!(matches!(returned.verdict(), ZoneCertificateVerdict::Accepted));
}


#[trace("FR-125-AC-4", "FR-125-AC-13", "FR-125-AC-23", "FR-245-AC-18")]
#[test]
fn possible_with_no_admitted_initial_point_is_not_certified() {
    let world = graph_world();
    let honest = proved(claim(&world, ZoneCheckLimits::default(), &Cancel::new()));
    for graph_claim in world.package.checked().state_graph_claims() {
        let mut certificate = fsl_replay::read_stored_certificate(&honest, &TestRoot::new().exec())
            .expect("native zones");
        certificate.obligation.kind =
            ObligationKind::StateGraphAuthored(graph_claim.occurrence().unwrap().clone());
        certificate.admitted = None;
        certificate.state_graph = matches!(
            graph_claim.form().view(),
            filament_checked::model::state_graph::StateGraphFormView::AlwaysPossible { .. }
        )
        .then(|| fsl_replay::StateGraphPart {
            form: fsl_replay::StateGraphCertificateForm::AlwaysPossible,
            ef_nodes: (0..certificate.nodes.len()).collect(),
        });
        let reference = world.reference("c");
        let checked = |empty: bool, bounded: bool| {
            let mut simulation = world.request();
            if empty {
                simulation.initial.clear();
            }
            if !bounded {
                simulation.universes.clear();
            }
            fsl_replay::check_state_graph_certificate(
                ZoneCertificateRequest {
                    identity: world.system().identity_limits(),
                    subject: fsl_replay::checked_subject(&simulation, Vec::new()).unwrap(),
                    package_provision: Ok(None),
                    model: "M",
                    max_clocks: DEFAULT_MAX_CLOCKS,
                    item: CertifiedItem::StateGraph {
                        claim: graph_claim,
                        over: graph_claim.over().map(|_| &reference),
                    },
                },
                &certificate.obligation,
                &certificate,
                CertificateCheckLimits::default(),
                &mut TestRoot::new().exec(),
            )
            .map(|checked| checked.into_observations())
        };
        let valid = checked(false, true).expect("the honest subject");
        assert!(
            matches!(valid.0, ZoneCertificateVerdict::Accepted),
            "{}: {valid:?}",
            graph_claim.name()
        );
        let empty = checked(true, true);
        assert!(
            matches!(
                empty,
                Err(ZoneCertificateRefusal::Vacuous(
                    TimedVacuity::NoInitialState
                ))
            ),
            "{}: {empty:?}",
            graph_claim.name()
        );
        if graph_claim.over().is_some() {
            let unbounded = checked(true, false);
            assert!(
                matches!(unbounded, Err(ZoneCertificateRefusal::TimedSubject(ref refusal))
                    if matches!(refusal.as_ref(), fsl_eval::simulation::model::TimedSubjectRefusal::NotSimulated(
                        fsl_eval::simulation::NotSimulated::RequiresBound(_)))),
                "RequiresBound precedes empty scope: {unbounded:?}"
            );
        }
    }
}

#[trace("FR-125-AC-13", "FR-125-AC-23", "FR-245-AC-18")]
#[test]
fn state_graph_admission_keeps_conflicting_identity_and_its_priority() {
    use serde_json::json;
    let mut doc: serde_json::Value = serde_json::from_slice(&document(&[], &[])).unwrap();
    let mut derived = doc["types"][1].clone();
    derived["identity"] = json!("ix://test/timed/DerivedCall");
    derived["displayName"] = json!("DerivedCall");
    derived["supertypes"] = json!(["ix://test/timed/Call"]);
    derived["fields"] = json!([]);
    doc["types"].as_array_mut().unwrap().push(derived);
    let mut population = doc["populations"][0].clone();
    population["identity"] = json!("ix://test/timed/derived_calls");
    population["displayName"] = json!("derived_calls");
    population["members"] = json!(["ix://test/timed/DerivedCall"]);
    doc["populations"].as_array_mut().unwrap().push(population);
    let time = DENSE.replace("time M dense unit ms;", "time M::Call dense unit ms;");
    let mut world = crate::timed_world::world(
        &serde_json::to_vec(&doc).unwrap(),
        INFINITE,
        &format!("{time}possible PO using v over (c: M::Call) {{ c.phase = 0 }}\n"),
    );
    let mut snapshot: serde_json::Value =
        serde_json::from_slice(world.documents.snapshots.values().next().unwrap()).unwrap();
    let mut second = snapshot["populations"][0].clone();
    second["population"] = json!("ix://test/timed/derived_calls");
    second["objects"][0]["type"] = json!("ix://test/timed/DerivedCall");
    snapshot["populations"].as_array_mut().unwrap().push(second);
    let bytes = serde_json::to_vec(&snapshot).unwrap();
    let reference = fsl_semantics::model::observation::document_reference(&bytes).unwrap();
    world.initial = vec![reference.clone()];
    world.documents.snapshots.clear();
    world.documents.snapshots.insert(reference, bytes);
    let original = graph_world();
    let mut certificate = fsl_replay::read_stored_certificate(
        &proved(claim(&original, ZoneCheckLimits::default(), &Cancel::new())),
        &TestRoot::new().exec(),
    )
    .expect("native zones");
    let graph_claim = &world.package.checked().state_graph_claims()[0];
    certificate.obligation.kind =
        ObligationKind::StateGraphAuthored(graph_claim.occurrence().unwrap().clone());
    certificate.admitted = None;
    let over = original.reference("c");
    for (bounded, empty) in [(true, false), (false, false), (true, true), (false, true)] {
        let mut simulation = world.request();
        if bounded {
            simulation
                .universes
                .push(fsl_eval::simulation::model::PopulationUniverse {
                    population: filament_checked::key::DeclarationKey {
                        package: "test/timed".to_owned(),
                        node: "ix://test/timed/derived_calls".to_owned(),
                    },
                    keys: vec!["c".to_owned()],
                });
        }
        if empty {
            simulation.initial.clear();
        }
        let result = fsl_replay::check_state_graph_certificate(
            ZoneCertificateRequest {
                identity: world.system().identity_limits(),
                subject: fsl_replay::checked_subject(&simulation, Vec::new()).unwrap(),
                package_provision: Ok(None),
                model: "M",
                max_clocks: DEFAULT_MAX_CLOCKS,
                item: CertifiedItem::StateGraph {
                    claim: graph_claim,
                    over: Some(&over),
                },
            },
            &certificate.obligation,
            &certificate,
            CertificateCheckLimits::default(),
            &mut TestRoot::new().exec(),
        )
        .map(|checked| checked.into_observations());
        if !bounded {
            assert!(
                matches!(result, Err(ZoneCertificateRefusal::TimedSubject(ref error))
                if matches!(error.as_ref(), fsl_eval::simulation::model::TimedSubjectRefusal::NotSimulated(fsl_eval::simulation::NotSimulated::RequiresBound(_)))),
                "{result:?}"
            );
        } else if empty {
            assert!(
                matches!(
                    result,
                    Err(ZoneCertificateRefusal::Vacuous(
                        TimedVacuity::NoInitialState
                    ))
                ),
                "{result:?}"
            );
        } else {
            let Err(ZoneCertificateRefusal::TimedSubject(error)) = result else {
                panic!("native conflicting identity: {result:?}");
            };
            let fsl_eval::simulation::model::TimedSubjectRefusal::NotSimulated(
                fsl_eval::simulation::NotSimulated::ConflictingIdentity(conflict),
            ) = *error
            else {
                panic!("the original conflict is retained: {error:?}");
            };
            assert_eq!(conflict.key, "c");
            let mut types = [conflict.first_type.as_str(), conflict.second_type.as_str()];
            types.sort_unstable();
            assert_eq!(
                types,
                ["ix://test/timed/Call", "ix://test/timed/DerivedCall"]
            );
        }
    }
}

#[trace("FR-125-AC-7", "FR-125-AC-13", "FR-245-AC-18")]
#[test]
fn state_graph_scope_admission_precedes_the_written_reference_check() {
    let world = graph_world();
    let honest = proved(claim(&world, ZoneCheckLimits::default(), &Cancel::new()));
    for graph_claim in world
        .package
        .checked()
        .state_graph_claims()
        .iter()
        .filter(|claim| claim.over().is_some())
    {
        let mut certificate = fsl_replay::read_stored_certificate(&honest, &TestRoot::new().exec())
            .expect("native zones");
        certificate.obligation.kind =
            ObligationKind::StateGraphAuthored(graph_claim.occurrence().unwrap().clone());
        certificate.admitted = None;
        certificate.state_graph = matches!(
            graph_claim.form().view(),
            filament_checked::model::state_graph::StateGraphFormView::AlwaysPossible { .. }
        )
        .then(|| fsl_replay::StateGraphPart {
            form: fsl_replay::StateGraphCertificateForm::AlwaysPossible,
            ef_nodes: vec![0],
        });
        let missing = world.reference("missing");
        for no_instance in [false, true] {
            let mut simulation = world.request();
            let mut empty_snapshots = std::collections::BTreeMap::new();
            if no_instance {
                simulation.universes[0].keys.clear();
                let mut snapshot: serde_json::Value =
                    serde_json::from_slice(world.documents.snapshots.values().next().unwrap())
                        .unwrap();
                snapshot["populations"][0]["objects"] = serde_json::json!([]);
                let bytes = serde_json::to_vec(&snapshot).unwrap();
                let initial =
                    fsl_semantics::model::observation::document_reference(&bytes).unwrap();
                empty_snapshots.insert(initial.clone(), bytes);
                simulation.initial = vec![initial];
                simulation.snapshots = &empty_snapshots;
            }
            let result = fsl_replay::check_state_graph_certificate(
                ZoneCertificateRequest {
                    identity: world.system().identity_limits(),
                    subject: fsl_replay::checked_subject(&simulation, Vec::new()).unwrap(),
                    package_provision: Ok(None),
                    model: "M",
                    max_clocks: DEFAULT_MAX_CLOCKS,
                    item: CertifiedItem::StateGraph {
                        claim: graph_claim,
                        over: Some(&missing),
                    },
                },
                &certificate.obligation,
                &certificate,
                CertificateCheckLimits::default(),
                &mut TestRoot::new().exec(),
            )
            .map(|checked| checked.into_observations());
            if no_instance {
                assert!(
                    matches!(
                        result,
                        Err(ZoneCertificateRefusal::Vacuous(TimedVacuity::NoInstance))
                    ),
                    "{}: {result:?}",
                    graph_claim.name()
                );
            } else {
                assert!(
                    matches!(result, Err(ZoneCertificateRefusal::Undecided)),
                    "{}: {result:?}",
                    graph_claim.name()
                );
            }
        }
    }
}
