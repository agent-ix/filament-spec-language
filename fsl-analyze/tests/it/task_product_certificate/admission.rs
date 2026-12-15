// SPDX-License-Identifier: AGPL-3.0-or-later
//! The checker binds every selected task declaration before closure.

use super::*;

fn selected_world(mixed: bool, alias: bool, mode: bool) -> World {
    let document = document(&[], &[("fire_a", &["phase"]), ("fire_b", &["phase"])]);
    let foreign = crate::timed_world::renamed_package(&document, "test/foreign");
    let imported = if alias { "test/timed" } else { "test/foreign" };
    let time_n = if alias { "" } else { "time N dense unit ms;\n" };
    let second = if mixed {
        "release S.b on N::Call::fire_b;"
    } else {
        ""
    };
    let release_model = if mixed || mode { "M" } else { "N" };
    let switch = if mode {
        "mode S hi on N::Call::fire_b;"
    } else {
        ""
    };
    crate::timed_world::world_built_with_packages(
        &document,
        &[&foreign],
        TIMED,
        &format!(
            "model N = \"{imported}\";\n{DENSE}\
         {time_n}\
         taskset S {{ task a periodic 4 ms deadline 4 ms bcet 1 ms wcet 1 ms priority 1 lo;\
         task b periodic 4 ms deadline 4 ms bcet 1 ms wcet 1 ms priority 2 lo; }}\n\
         schedulable SFp on S under fixed_priority;\n\
         release S.a on {release_model}::Call::fire_a;\n{second}\n{switch}\n\
         post A using v on M::Call::fire_a {{ self.phase = pre(self.phase) }}\n\
         post B using v on M::Call::fire_b {{ self.phase = pre(self.phase) }}\n"
        ),
    )
}

fn certificate_for_selection(world: &World, finite: bool) -> Certificate {
    let mut certificate = no_release_certificate(&no_release(), "NFp");
    certificate.obligation =
        fsl_semantics::source::schedule_claim_occurrence(claim_of(world, "SFp")).unwrap();
    if finite {
        let member = certificate.task_product.as_mut().unwrap();
        member.time_progress.method = fsl_replay::TaskClosureMethod::ClosedFiniteProduct;
        member.time_progress.live_job_cap = 1;
        member.time_progress.closure =
            fsl_replay::TaskClosureEvidence::RecomputeAllReachableSuccessors;
    }
    certificate
}

#[trace("FR-249-AC-18")]
#[test]
fn a_foreign_model_alias_cannot_hide_every_task_release() {
    for mixed in [false, true] {
        let world = selected_world(mixed, false, false);
        for finite in [false, true] {
            let certificate = certificate_for_selection(&world, finite);
            let checked = verdict(
                &world,
                "SFp",
                &certificate,
                CertificateCheckLimits::default(),
            );
            assert!(matches!(checked, Err(ZoneCertificateRefusal::TaskProductPlan(ref refusal))
                if matches!(refusal.as_ref(), fsl_eval::simulation::model::TaskProductPlanRefusal::UnknownTimedOperation)),
                "every selected binding must belong to this product: mixed={mixed} finite={finite}: {checked:?}");
        }
    }
}

#[trace("FR-249-AC-18")]
#[test]
fn an_unrelated_model_mode_switch_is_outside_the_selected_product() {
    let no_switch = mode_product(None);
    let built = build(&no_switch, "SFp");
    assert_task_verdict(
        verdict(&no_switch, "SFp", &built.certificate, correctness_limits()),
        Ok(ZoneCertificateVerdict::Accepted),
        format_args!("complete S product without a switch"),
    );
    assert!(
        built.quotient.identities.iter().any(|identity| {
            let source = match identity {
                QuotientIdentity::Source(step) => Some(step),
                QuotientIdentity::Template(step) => step.source_transition.as_ref(),
            };
            source.is_some_and(|step| step.operation().contains("Call/fire_b\""))
        }),
        "the switch operation is reached in the source quotient"
    );

    let foreign = mode_product(Some("N"));
    let mut certificate = built.certificate;
    certificate.obligation =
        fsl_semantics::source::schedule_claim_occurrence(claim_of(&foreign, "SFp")).unwrap();
    assert_task_verdict(
        verdict(&foreign, "SFp", &certificate, correctness_limits()),
        Ok(ZoneCertificateVerdict::Accepted),
        format_args!("a foreign switch leaves the complete S product unchanged"),
    );

    let local = mode_product(Some("M"));
    let switched = build(&local, "SFp");
    assert_task_verdict(
        verdict(&local, "SFp", &switched.certificate, correctness_limits()),
        Ok(ZoneCertificateVerdict::Accepted),
        format_args!("the paired local switch has its own accepted product"),
    );
    assert_eq!(
        built.quotient.initials[0].key, switched.quotient.initials[0].key,
        "both products begin at the same source and low-mode scheduler state"
    );
    assert_ne!(
        built
            .quotient
            .vertices
            .iter()
            .map(|v| &v.key)
            .collect::<std::collections::BTreeSet<_>>(),
        switched
            .quotient
            .vertices
            .iter()
            .map(|v| &v.key)
            .collect::<std::collections::BTreeSet<_>>(),
        "selecting the reachable local switch changes the quotient"
    );
}

pub(crate) fn mode_product(binding: Option<&str>) -> World {
    let doc = document(&[], &[("fire_a", &["phase"]), ("fire_b", &["phase"])]);
    let foreign = crate::timed_world::renamed_package(&doc, "test/foreign");
    let switch = binding
        .map(|model| format!("mode S hi on {model}::Call::fire_b;\n"))
        .unwrap_or_default();
    crate::timed_world::world_built_with_packages(
        &doc,
        &[&foreign],
        TIMED,
        &format!(
            "model N = \"test/foreign\";\n{DENSE}\
         taskset S {{ task a periodic 4 ms deadline 4 ms bcet 1 ms wcet 1 ms priority 1 lo;\
         task b periodic 4 ms deadline 4 ms bcet 1 ms wcet 1 ms priority 2 lo; }}\n\
         schedulable SFp on S under fixed_priority;\n\
         release S.a on M::Call::fire_a;\nrelease S.b on M::Call::fire_b;\n{switch}\
         post A using v on M::Call::fire_a {{ self.phase = pre(self.phase) }}\n\
         post B using v on M::Call::fire_b {{ self.phase = pre(self.phase) }}\n"
        ),
    )
}

#[trace("FR-249-AC-18", "FSpec-FR-418-AC-14")]
#[test]
fn same_identity_release_and_mode_aliases_are_bound_before_no_release_closure() {
    for mode in [false, true] {
        let world = sole_alias(mode);
        let free = alias_world(mode, false);
        // Only the release declaration is absent. The mode switch, source
        // operation and its postcondition stay in both worlds.
        let mut certificate = no_release_certificate(&free, "SFp");
        assert_task_verdict(
            verdict(&free, "SFp", &certificate, correctness_limits()),
            Ok(ZoneCertificateVerdict::Accepted),
            format_args!("honest release-free source closure: mode={mode}"),
        );
        let system = world.system();
        let timed = TimedSystem::new(&system, "M").unwrap();
        let product = TaskProductSystem::new(timed, "SFp").unwrap();
        let plan = product.plan();
        assert_eq!(plan.releases.len(), 1);
        let release = &plan.releases[0];
        assert_eq!(release.release.operation().model(), "N");
        assert_eq!(release.task.name(), "b");
        assert_eq!(plan.mode_switches.len(), usize::from(mode));
        if mode {
            assert_eq!(plan.mode_switches[0].operation, release.operation);
        }
        assert_source_closure(product.source(), &certificate);
        let releasing = certificate
            .edges
            .iter()
            .find(|edge| {
                edge.transition
                    .as_ref()
                    .is_some_and(|step| step.operation() == release.operation)
            })
            .expect("the complete source closure reaches the sole release operation")
            .from;
        assert!(certificate.initials.contains(&releasing));
        // Bind only the obligation header to the original selected claim.
        // The entire producer body remains the accepted release-free proof.
        certificate.obligation =
            fsl_semantics::source::schedule_claim_occurrence(claim_of(&world, "SFp")).unwrap();
        assert!(
            fsl_analyze::zone_check::no_release_task_product_certificate(
                &product,
                certificate.obligation.clone(),
                fsl_analyze::zone_check::ZoneCheckLimits::default(),
                &Cancel::new(),
            )
            .expect("the aliased source search completes")
            .is_none(),
            "the producer retains the reachable release: mode={mode}"
        );
        assert_task_rejection(
            rejected(verdict(&world, "SFp", &certificate, correctness_limits())),
            (CertificateRule::SuccessorMissing, node_at(releasing)),
            format_args!("the sole aliased release prevents no-release closure: mode={mode}"),
        );
    }
}

/// Compare the release-free proof with the full timed source graph explored
/// independently of the scheduler in the release-backed world.
fn assert_source_closure(timed: &TimedSystem<'_, '_>, certificate: &Certificate) {
    let graph = fsl_analyze::zone_check::explore_timed_state_graph(
        timed,
        fsl_analyze::zone_check::ZoneCheckLimits::default(),
        &Cancel::new(),
    )
    .expect("the complete timed source graph");
    assert!(graph.undefined.is_empty());
    assert_eq!(graph.initials, certificate.initials);
    assert_eq!(graph.nodes.len(), certificate.nodes.len());
    for (node, stored) in graph.nodes.iter().zip(&certificate.nodes) {
        let (_, key) = timed
            .system()
            .state_key(&node.state, timed.system().identity_limits())
            .unwrap();
        assert_eq!(key, stored.state_key);
        assert_eq!(producer_zone(&node.zone), stored.zone);
    }
    assert_eq!(graph.edges.len(), certificate.edges.len());
    for (edge, stored) in graph.edges.iter().zip(&certificate.edges) {
        assert_eq!((edge.from, edge.to), (stored.from, stored.to));
        assert_eq!(Some(edge.part_index), stored.part);
        assert_eq!(Some(&edge.transition), stored.transition.as_ref());
    }
}

pub(crate) fn sole_alias(mode: bool) -> World {
    alias_world(mode, true)
}

fn alias_world(mode: bool, with_release: bool) -> World {
    let release = if with_release {
        "release S.b on N::Call::fire_b;\n"
    } else {
        ""
    };
    let switch = if mode {
        "mode S hi on N::Call::fire_b;\n"
    } else {
        ""
    };
    world(
        &document(&[], &[("fire_b", &["phase"])]), TIMED, &format!(
            "model N = \"test/timed\";\n{DENSE}\
             taskset S {{ task b periodic 4 ms deadline 4 ms bcet 1 ms wcet 1 ms priority 1 lo; }}\n\
             schedulable SFp on S under fixed_priority;\n\
             {release}{switch}\
             post B using v on M::Call::fire_b {{ self.phase = pre(self.phase) }}\n"
        ),
    )
}

#[trace("FR-249-AC-18", "FSpec-FR-418-AC-14")]
#[test]
fn unrelated_task_declarations_leave_a_genuine_no_release_product_accepted() {
    let world = unrelated_declarations();
    let certificate = no_release_certificate(&world, "NFp");
    assert_task_verdict(
        verdict(
            &world,
            "NFp",
            &certificate,
            CertificateCheckLimits::default(),
        ),
        Ok(ZoneCertificateVerdict::Accepted),
        format_args!("unrelated releases do not enter N"),
    );
}

pub(crate) fn unrelated_declarations() -> World {
    let doc = document(&[], &[]);
    let other =
        crate::timed_world::renamed_package(&document(&[], &[("go", &["phase"])]), "test/other");
    crate::timed_world::world_built_with_packages(&doc, &[&other], TIMED, &format!(
        "model F = \"test/other\";\n{DENSE}\
         taskset N {{ task a periodic 4 ms deadline 4 ms bcet 1 ms wcet 2 ms priority 1 lo; }}\n\
         schedulable NFp on N under fixed_priority;\n\
         taskset Other {{ task b periodic 4 ms deadline 4 ms bcet 1 ms wcet 1 ms priority 1 lo; }}\n\
         release Other.b on F::Call::go;\nmode Other hi on F::Call::go;\n"
    ))
}

pub(crate) fn alias_product(binding: &str, switch: bool) -> World {
    let mode = if switch {
        format!("mode S hi on {binding}::Call::fire_b;\n")
    } else {
        String::new()
    };
    world(
        &document(&[], &[("fire_a", &["phase"]), ("fire_b", &["phase"])]),
        TIMED,
        &format!(
            "model N = \"test/timed\";\n{DENSE}\
         taskset S {{ task a periodic 4 ms deadline 4 ms bcet 1 ms wcet 1 ms priority 1 lo;\
         task b periodic 4 ms deadline 4 ms bcet 1 ms wcet 1 ms priority 2 lo; }}\n\
         schedulable SFp on S under fixed_priority;\n\
         release S.a on M::Call::fire_a;\nrelease S.b on {binding}::Call::fire_b;\n{mode}\
         post A using v on M::Call::fire_a {{ self.phase = pre(self.phase) }}\n\
         post B using v on M::Call::fire_b {{ self.phase = pre(self.phase) }}\n"
        ),
    )
}

#[trace("FR-249-AC-7", "FR-249-AC-13", "FR-249-AC-18", "FSpec-FR-418-AC-13")]
#[test]
fn a_complete_product_certificate_accepts_same_identity_release_aliases() {
    for switch in [false, true] {
        let canonical = alias_product("M", switch);
        let mut certificate = build(&canonical, "SFp").certificate;
        assert_task_verdict(
            verdict(&canonical, "SFp", &certificate, correctness_limits()),
            Ok(ZoneCertificateVerdict::Accepted),
            format_args!("honest canonical control"),
        );
        let aliased = alias_product("N", switch);
        certificate.obligation =
            fsl_semantics::source::schedule_claim_occurrence(claim_of(&aliased, "SFp")).unwrap();
        assert_task_verdict(
            verdict(&aliased, "SFp", &certificate, correctness_limits()),
            Ok(ZoneCertificateVerdict::Accepted),
            format_args!("same checked binding under N"),
        );
    }
}

#[trace("FR-249-AC-6", "FR-249-AC-18")]
#[test]
fn a_wrong_model_no_release_producer_certificate_is_refused_at_checker_admission() {
    let world = wrong_model_producer_world();
    check_wrong_model_producer_certificate(&world);
}

pub(crate) fn wrong_model_producer_world() -> World {
    let doc = document(&[], &[("fire", &["phase"])]);
    let other = crate::timed_world::renamed_package(&doc, "test/other");
    let time = DENSE.replace("time M dense unit ms;", "time N dense unit ms;");
    crate::timed_world::world_built_with_packages(
        &doc,
        &[&other],
        TIMED,
        &format!(
            "model N = \"test/other\";\n{time}\
         taskset S {{ task a periodic 1 ms deadline 1 ms bcet 2 ms wcet 2 ms priority 1 lo; }}\n\
         release S.a on M::Call::fire;\n\
         post Fire using v on M::Call::fire {{ self.phase = pre(self.phase) }}\n\
         schedulable SFp on S under fixed_priority;\n"
        ),
    )
}

fn check_wrong_model_producer_certificate(world: &World) {
    let system = world.system();
    let timed = TimedSystem::new(&system, "N").expect("the selected foreign model has dense time");
    let product =
        TaskProductSystem::new(timed, "SFp").expect("the producer accepts its selected model");
    let occurrence =
        fsl_semantics::source::schedule_claim_occurrence(claim_of(&world, "SFp")).unwrap();
    let stored = fsl_analyze::zone_check::no_release_task_product_certificate(
        &product,
        occurrence,
        fsl_analyze::zone_check::ZoneCheckLimits::default(),
        &Cancel::new(),
    )
    .expect("the public producer closes its selected source")
    .expect("the release belongs to a different model identity");
    let certificate = checked(stored);
    let result = check_zone_certificate(
        ZoneCertificateRequest {
            identity: world.system().identity_limits(),
            subject: fsl_replay::checked_subject(&world.request(), Vec::new()).unwrap(),
            package_provision: Ok(None),
            model: "N",
            max_clocks: DEFAULT_MAX_CLOCKS,
            item: CertifiedItem::Schedulability {
                claim: claim_of(&world, "SFp"),
            },
        },
        &certificate.obligation,
        &certificate,
        CertificateCheckLimits::default(),
        &Cancel::new(),
    );
    assert!(
        matches!(result, Err(ZoneCertificateRefusal::TaskProductPlan(ref error))
        if matches!(error.as_ref(), fsl_eval::simulation::model::TaskProductPlanRefusal::UnknownTimedOperation)),
        "the independent checker cannot inherit the producer's erased release: {result:?}"
    );
}
