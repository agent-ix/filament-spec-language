// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-315-AC-40's hyper-query size boundary and identity behavior.

use fsl_analyze::model_check::{ModelCheckRequest, ModelCheckRequestIdentity};
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::smt::{Measure, Refusal, SmtEncodingRefusal};
use fsl_replay::{
    encode_hyper_query, CheckedSubject, HyperProductIdentity, HyperQueryRequest, SmtEncodingLimits,
    SmtQueryKind,
};
use ix_trace_rs::trace;

use crate::vault_world::{non_interference, World};

#[test]
fn hyper_encoding_size_refusal_keeps_the_default_product_identity() {
    let world = World::new(&["v"], false, &non_interference("", ""));
    let subjects = [world.subject()];
    let instance = vec![("v".to_owned(), "v".to_owned())];

    fsl_eval::simulation::test_route::with_ctx(|ctx| {
        let default_request = HyperQueryRequest {
            clause: world.clause(),
            subjects: &subjects,
            instance: &instance,
            bounds: ctx.bounds(),
            encoding: SmtEncodingLimits::default(),
        };
        let default_identity = HyperProductIdentity::of(&default_request, ctx)
            .expect("the default request has a product identity");

        let request = HyperQueryRequest {
            clause: world.clause(),
            subjects: &subjects,
            instance: &instance,
            bounds: ctx.bounds(),
            encoding: SmtEncodingLimits {
                max_constants: 7,
                ..SmtEncodingLimits::default()
            },
        };
        let limited_identity = HyperProductIdentity::of(&request, ctx)
            .expect("encoding limits do not change the product identity");
        assert_eq!(limited_identity, default_identity);
        assert!(matches!(
            encode_hyper_query(request, SmtQueryKind::InductionBase { depth: 1 }),
            Err(SmtEncodingRefusal::Refused(Refusal::TooLarge {
                measure: Measure::Constants,
                value: 8,
                limit: 7,
                setting: "smt_encoding.max_constants",
            }))
        ));
    });
}

#[trace("TC-1250", "FR-315-AC-42")]
#[test]
fn model_check_request_smt_limits_have_the_specified_identity_effects() {
    fn checked_subject<'s>(subject: &ModelSubject<'s>) -> Option<CheckedSubject<'s>> {
        fsl_eval::simulation::test_route::with_ctx(|ctx| {
            fsl_analyze::analyze::checked_model_subject(subject, ctx)
                .expect("certificate subject fits the fixture bounds")
        })
    }

    let world = World::new(&["v"], false, &non_interference("", ""));
    let request = |smt_encoding, smt_run| ModelCheckRequest {
        native_execution_limits: Default::default(),
        fingerprint: None,
        spill_memory_ceiling_bytes: None,
        workers: 1,
        subject: world.subject(),
        temporal_clock_selections: &[],
        item: fsl_replay::ModelCheckItem::DeadlockFreedom,
        max_depth: None,
        limits: fsl_replay::ModelCheckLimits::default(),
        reductions: fsl_route::reductions::Reductions::default(),
        smt_encoding,
        smt_run,
    };

    let defaults = request(
        fsl_replay::SmtEncodingLimits::default(),
        fsl_replay::SmtRunLimits::default(),
    );
    assert_eq!(
        defaults.smt_encoding,
        fsl_replay::SmtEncodingLimits::default()
    );
    assert_eq!(defaults.smt_run, fsl_replay::SmtRunLimits::default());
    assert_eq!(
        defaults
            .certificate_request(None, checked_subject)
            .expect("a derived item names its package")
            .smt_encoding,
        defaults.smt_encoding,
        "the certificate checker receives the run's encoding limits"
    );
    let default_identity: ModelCheckRequestIdentity = defaults.identity();

    let constants_7 = request(
        fsl_replay::SmtEncodingLimits {
            max_constants: 7,
            ..fsl_replay::SmtEncodingLimits::default()
        },
        fsl_replay::SmtRunLimits::default(),
    );
    let constants_8 = request(
        fsl_replay::SmtEncodingLimits {
            max_constants: 8,
            ..fsl_replay::SmtEncodingLimits::default()
        },
        fsl_replay::SmtRunLimits::default(),
    );
    assert_ne!(constants_7.identity(), constants_8.identity());
    assert_eq!(
        constants_7
            .certificate_request(None, checked_subject)
            .expect("a derived item names its package")
            .smt_encoding,
        constants_7.smt_encoding
    );

    let time_1 = request(
        fsl_replay::SmtEncodingLimits::default(),
        fsl_replay::SmtRunLimits {
            max_solver_time: 1,
            ..fsl_replay::SmtRunLimits::default()
        },
    );
    assert_eq!(default_identity, time_1.identity());

    let steps_1 = request(
        fsl_replay::SmtEncodingLimits::default(),
        fsl_replay::SmtRunLimits {
            max_solver_steps: 1,
            ..fsl_replay::SmtRunLimits::default()
        },
    );
    assert_ne!(default_identity, steps_1.identity());
}
