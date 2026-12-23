// SPDX-License-Identifier: AGPL-3.0-or-later
//! A stop met while the checker reads its subjects is a stopped verdict.

use super::{
    letters_refused, open_refused, open_systems, timed_subject_refused, SubjectRefusal,
    ZoneCertificateRefusal, ZoneCertificateVerdict,
};
use crate::exec_fixture::Root;
use crate::refinement_cas::{cas_refines_counter, World};
use filament_exact::{Cancel, CancelCause, Stop};
use fsl_eval::simulation::model::{LettersRefusal, TimedSubjectRefusal};
use fsl_eval::simulation::ExpansionFailure;
use fsl_foundation::stop_record::StopCause;
use fsl_replay_base::result::terminal_data::IncompleteCause;
use ix_trace_rs::trace;

type Settled = Result<ZoneCertificateVerdict, ZoneCertificateRefusal<()>>;

const DEADLINE: Stop = Stop::Cancelled {
    cause: CancelCause::Deadline,
};

fn assert_deadline_verdict(settled: Settled) {
    assert!(
        matches!(
            &settled,
            Ok(ZoneCertificateVerdict::Stopped(IncompleteCause::Stopped { stop }))
                if stop.cause == StopCause::Deadline
        ),
        "{settled:?}"
    );
}

#[trace("TC-700", "FR-245-AC-8")]
#[test]
fn a_deadline_while_opening_refinement_subjects_is_a_stopped_verdict() {
    let world = World::new(&cas_refines_counter());
    let concrete = world.concrete_request();
    let cancel = Cancel::new();
    let root = Root::with_cancel(&cancel);
    let mut ctx = root.ctx();
    cancel.cancel(CancelCause::Deadline);
    let Err(refusal) = open_systems(
        &world.refinement(),
        &concrete,
        world.package(),
        vec![world.abstract_initial()],
        &mut ctx,
    ) else {
        panic!("an expired deadline opens no subject");
    };
    assert!(
        matches!(&refusal, SubjectRefusal::Stopped(_)),
        "the subjects report their stop: {refusal:?}"
    );
    assert_deadline_verdict(open_refused(refusal, &ctx));
}

#[trace("TC-700", "FR-245-AC-8")]
#[test]
fn a_stopped_timed_reading_is_a_stopped_verdict() {
    let root = Root::new();
    let ctx = root.ctx();
    for refusal in [
        TimedSubjectRefusal::Cancelled(CancelCause::Deadline),
        TimedSubjectRefusal::Construction(ExpansionFailure::from_stop(DEADLINE)),
    ] {
        assert_deadline_verdict(timed_subject_refused(refusal, &ctx));
    }
    let other: Settled = timed_subject_refused(
        TimedSubjectRefusal::NoTimedModel {
            model: "M".to_owned(),
        },
        &ctx,
    );
    assert!(
        matches!(&other, Err(ZoneCertificateRefusal::TimedSubject(_))),
        "{other:?}"
    );
}

#[trace("TC-700", "FR-245-AC-8")]
#[test]
fn stopped_letter_preparation_is_a_stopped_verdict() {
    let root = Root::new();
    let ctx = root.ctx();
    assert_deadline_verdict(letters_refused(
        LettersRefusal::Stopped(
            fsl_foundation::stop_record::StopRecord::from_kernel(DEADLINE, "storage.session_bytes")
                .expect("a deadline is a stop record"),
        ),
        &ctx,
    ));
    let other: Settled = letters_refused(LettersRefusal::OverNotReference, &ctx);
    assert!(
        matches!(&other, Err(ZoneCertificateRefusal::Undecided)),
        "{other:?}"
    );
}
