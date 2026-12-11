// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fresh owner-boundary controls with an actual VM-produced family. These
//! controls make no complete H/Terminal production claim.

use super::*;
use crate::simulation::model::ModelEvaluator;
use filament_exact::{Cancel, CancelCause};
use fsl_foundation::budget::{DiagnosticGrant, DiagnosticStop};
use ix_trace_rs::trace;

const SOURCE: &str = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile p = "filament.protocol.finite-global/v1";
model M = "example/config-version";
function refers using v(): Boolean pure { protocol Named }
protocol Named using p over (c: M::ConfigVersion) on origin {
  role R on M::ConfigVersion;
  run sequence Main { check Ready using v { true }; }
  finish End as (finished: Boolean) { true };
}
"#;

pub(super) fn with_source(run: impl FnOnce(&fsl_package::CheckedPackage)) {
    let models = fsl_model_intake::package_input([include_bytes!(
        "../../../../../../../examples/config-version/model.semantic-ir.json"
    )
    .as_slice()])
    .expect("original native model input");
    super::super::super::source_tests::with_source(SOURCE, &models, |source, _| run(source));
}

pub(super) fn native_family(
    source: &fsl_package::CheckedPackage,
    diagnostics: &LoadBufferingDiagnostics<'_>,
) -> Production<usize> {
    use super::super::super::source_tests::SESSION;
    let mut producers = diagnostics.producers.borrow_mut();
    let function = source
        .checker_record()
        .function_identity("refers")
        .expect("actual function");
    producers
        .with_copy_inputs(|budget| budget.retain_node_input(&function))
        .unwrap_or_else(|_| panic!("actual input admission"))
        .expect("same constructor owner");
    let points = super::super::prepare_source_points(
        source.checked(),
        &[],
        diagnostics.owner,
        &mut producers,
        SESSION,
    )
    .unwrap_or_else(|_| panic!("original point table"));
    let original = producers
        .with_copy_inputs(|budget| {
            source.evaluate_join_predicate_with_points_diagnostic(
                &function,
                Vec::new(),
                (SESSION, IdentityLimits::default()),
                diagnostics.owner,
                (&points, budget),
            )
        })
        .unwrap_or_else(|_| panic!("same actual VM owner"))
        .expect("actual detecting evaluation");
    assert!(matches!(
        &original,
        DiagnosticEvaluation::FamilyRefused {
            location: Some(_),
            ..
        }
    ));
    let point = points.selected_index();
    assert!(
        point.is_some(),
        "actual native selector, not a supplied location"
    );
    // Move the actual VM result through the existing native preparation-stop
    // carrier. No warning prefix or H completion oracle is supplied here.
    Err((
        Box::new(SetupStop::native(native::Stop::evaluation(original))),
        None,
        point,
    ))
}

pub(super) fn grant(work: u64) -> DiagnosticGrant {
    let mut scalar_limits = super::super::super::source_tests::LIMITS;
    scalar_limits.work_units = work;
    DiagnosticGrant {
        retained_bytes: 100_000_000,
        scalar_limits,
        max_candidates: 10_000,
    }
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn fresh_native_family_retains_original_box_point_and_unavailable_projection_after_owner_drop() {
    with_source(|source| {
        let request = Cancel::new();
        let _polls = request.count_charges();
        let grant = grant(100_000_000);
        let owner = grant.budget(&request);
        let diagnostics = LoadBufferingDiagnostics::new(&owner, &grant);
        let production = native_family(source, &diagnostics);
        let raw_usage = owner.usage();
        let stream = diagnostics.finish_production(production);
        assert!(!stream.is_complete());
        assert!(stream.has_family_projection_failure());
        assert!(matches!(
            &stream.family_projection_failure,
            Some(super::super::family_projection::FamilyProjectionError::Unavailable(_))
        ));
        assert!(stream.point().is_some());
        assert!(stream.warnings().is_empty());
        assert!(!stream.has_later_preparation_stop());
        assert!(stream.usage().work_units > raw_usage.work_units);
        let recorded = stream.usage();
        owner.cancel(CancelCause::Deadline);
        drop(diagnostics);
        drop(owner);
        let DiagnosticEvaluation::FamilyRefused {
            cause,
            location: Some(_),
            ..
        } = stream
            .native_evaluation()
            .expect("same original detecting record")
        else {
            panic!("native refusal cannot become the later projection failure");
        };
        assert_eq!(cause.catalog_code().code(), "unknown_required_feature");
        assert_eq!(cause.catalog_code().cause(), "unsupported-feature");
        assert_eq!(stream.usage(), recorded);
        assert!(stream.try_into_complete::<()>().is_err());
        assert_eq!(request.charges(), 0);
        assert_eq!(request.tripped(), None);
    });
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn fresh_native_family_keeps_semantic_first_stop_when_projection_work_is_denied() {
    let mut raw_work = None;
    with_source(|source| {
        let request = Cancel::new();
        let grant = grant(100_000_000);
        let owner = grant.budget(&request);
        let diagnostics = LoadBufferingDiagnostics::new(&owner, &grant);
        let original = native_family(source, &diagnostics);
        raw_work = Some(owner.usage().work_units);
        drop(original);
    });
    let raw_work = raw_work.expect("actual VM work, not a guessed tariff");
    with_source(|source| {
        let request = Cancel::new();
        let _polls = request.count_charges();
        let grant = grant(raw_work);
        let owner = grant.budget(&request);
        let diagnostics = LoadBufferingDiagnostics::new(&owner, &grant);
        let original = native_family(source, &diagnostics);
        assert_eq!(owner.usage().work_units, raw_work);
        let stream = diagnostics.finish_production(original);
        assert!(matches!(
            stream.native_evaluation(),
            Some(DiagnosticEvaluation::FamilyRefused {
                location: Some(_),
                ..
            })
        ));
        assert!(matches!(&stream.family_projection_failure,
            Some(super::super::family_projection::FamilyProjectionError::Owner(
                super::super::super::admission::ProjectionStop::Owned(BudgetStop::Accounting(limit))
            )) if limit.limit_kind == filament_exact::LimitKind::WorkUnits
                && limit.limit == raw_work && limit.consumed == raw_work));
        assert!(
            stream.budget_stop().is_none(),
            "the original semantic stop remains first"
        );
        assert_eq!(stream.usage().work_units, raw_work);
        assert!(stream.point().is_some());
        owner.cancel(CancelCause::Requested);
        assert!(stream.has_family_projection_failure());
        assert_eq!(request.charges(), 0);
        assert_eq!(request.tripped(), None);
    });
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn public_fixed_and_real_source_bare_complete_paths_do_not_invoke_family_projection() {
    // A bounded finite model exercises the same actual factory routes without
    // making completion depend on the example's 1001-value universe.
    super::super::factory_tests::with_boolean_order_systems("true", |source, bare| {
        for system in [source, bare] {
            let session = system.model.native_protocol_session_policy();
            let request = Cancel::new();
            let grant = grant(100_000_000);
            let owner = grant.budget(&request);
            let diagnostics = LoadBufferingDiagnostics::new(&owner, &grant);
            let (stream, output) = diagnostics.produce_with_output(
                system,
                IdentityLimits::default(),
                session,
                &mut |_, _, _| Ok(()),
                &mut |_| Ok(()),
            );
            assert!(output.is_some());
            assert!(
                stream.is_complete(),
                "real Source/Bare completion: budget={:?}, native={:?}",
                stream.budget_stop(),
                stream.native_evaluation()
            );
            assert!(!stream.has_family_projection_failure());
            assert!(stream.try_into_complete::<()>().is_ok());
        }
    });
    let request = Cancel::new();
    let mut grant = grant(0);
    grant.retained_bytes = 0;
    let owner = grant.budget(&request);
    owner.cancel(CancelCause::Requested);
    let diagnostics = LoadBufferingDiagnostics::new(&owner, &grant);
    let stream: OwnedDiagnosticStream<()> = diagnostics.produce_unavailable_context(
        IdentityLimits::default(),
        super::super::super::source_tests::SESSION,
    );
    assert!(!stream.has_family_projection_failure());
    assert_eq!(stream.usage().work_units, 0);
    assert_eq!(stream.usage().retained_bytes, 0);
    assert!(matches!(
        stream.native_evaluation(),
        Some(DiagnosticEvaluation::Stopped {
            cause: DiagnosticStop::ContextUnavailable(_),
            ..
        })
    ));
}
