// SPDX-License-Identifier: AGPL-3.0-or-later
//! The checker binds every selected task declaration before closure.

use super::*;

fn selected_world(mixed: bool, alias: bool, mode: bool) -> World {
    let document = document(&[], &[("fire_a", &["phase"]), ("fire_b", &["phase"])]);
    let foreign = crate::timed_world::renamed_package(&document, "test/foreign");
    let imported = if alias { "test/timed" } else { "test/foreign" };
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
         time N dense unit ms;\n\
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

#[trace("FR-249-AC-6", "FR-249-AC-7", "FR-249-AC-18")]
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

#[trace("FR-249-AC-13", "FR-249-AC-18")]
#[test]
fn a_foreign_mode_switch_cannot_be_removed_from_the_selected_product() {
    let world = selected_world(false, false, true);
    let certificate = certificate_for_selection(&world, false);
    let checked = verdict(
        &world,
        "SFp",
        &certificate,
        CertificateCheckLimits::default(),
    );
    assert!(
        matches!(checked, Err(ZoneCertificateRefusal::TaskProductPlan(_))),
        "{checked:?}"
    );
}

#[trace("FR-249-AC-7", "FR-249-AC-13", "FR-249-AC-18")]
#[test]
fn same_identity_release_and_mode_aliases_are_bound_before_no_release_closure() {
    for mode in [false, true] {
        let world = selected_world(true, true, mode);
        let certificate = certificate_for_selection(&world, false);
        let checked = verdict(
            &world,
            "SFp",
            &certificate,
            CertificateCheckLimits::default(),
        );
        assert!(matches!(checked, Ok(ZoneCertificateVerdict::Rejected(_))),
            "same-identity aliases select a product, whose invalid certificate is then rejected: {checked:?}");
    }
}
