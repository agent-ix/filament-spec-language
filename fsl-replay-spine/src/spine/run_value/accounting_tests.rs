// SPDX-License-Identifier: AGPL-3.0-or-later
//! Genuine call-world acceptance for canonical conversion accounting.

use crate::reference_codec::ReferenceCodec;
use filament_exact::{Cancel, IntegerDecimalBudget, Reservation, ReservationDenied, Value};
use filament_semantic_value::supplied_stop::{SuppliedLimits, SuppliedPhase, SuppliedRun};
use fsl_package::ReferenceCatalog;
use fsl_semantics::model::accounting::{NormalizationChargePoint, NormalizationLimitKind};
use fsl_semantics::model::intake::ModelPackageInput;
use serde_json::json;


use super::fixture::fixture;

#[derive(Default)]
struct ConversionWork(u64);
impl Reservation for ConversionWork {
    fn reserve(&mut self, _: usize) -> Result<(), ReservationDenied> {
        Ok(())
    }
}
impl IntegerDecimalBudget for ConversionWork {
    fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        self.0 = self.0.checked_add(units).ok_or(ReservationDenied)?;
        Ok(())
    }
}

/// Trace: FR-650-AC-21
#[test]
fn canonical_run_catalog_preserves_normalization_work_denial() {
    let baseline = fixture(None);
    let consumed = baseline
        ._compiled
        .models
        .selected_models()
        .consumed(NormalizationLimitKind::WorkUnits);
    let fixture = fixture(Some(consumed));
    let models = fixture._compiled.models.selected_models();
    let mut budget = super::NormalizationReferenceBudget::source(
        models,
        NormalizationChargePoint::ReferenceCatalog,
    );
    ReferenceCatalog::from_checked_call(&fixture._compiled.package, models, &mut budget)
        .expect_err("catalog cannot replace the original normalization allowance");
    let denial = budget
        .take_normalization_failure()
        .expect("original typed normalization denial");
    assert_eq!(denial.limit_kind, NormalizationLimitKind::WorkUnits);
    assert_eq!(denial.limit, consumed);
    assert_eq!(denial.consumed, consumed);
    assert_eq!(
        denial.charge_point,
        NormalizationChargePoint::ReferenceCatalog
    );
    assert!(denial.next_charge > 0);
}

/// Review FND-003: zero conversion allowance stops before collection staging.
#[test]
fn review_fix_canonical_staging_admits_conversion_before_allocation() {
    let packages = ModelPackageInput::new();
    let compiled = crate::spine::compose(fsl_foundation::SourceIdentity::new("test", "conversion-before-copy"),
        "conversion.native", b"language \"ix:native\" edition \"1-draft\"; profile v = \"filament.value.complete/v1\"; function keep using v(flag: Boolean, x: Sequence<Integer>[0, 50000]): Sequence<Integer>[0, 50000] pure { x }",
        &packages, &crate::spine::DependencyInput::default(), crate::spine::SpineLimits::default()).unwrap();
    let scope = compiled.package.checked().scope();
    let bounds = crate::route::test_bounds();
    let exec = crate::route::route_exec(&bounds);
    let forms = super::Forms::new(scope.types(), scope.enums(), &exec);
    let declared = &compiled
        .package
        .checked()
        .functions()
        .callable("keep")
        .unwrap()
        .parameters()[1]
        .1;
    let input =
        json!({"type":"sequence", "elements": vec![json!({"type":"integer","value":"5"}); 50_000]});
    let run = std::sync::Mutex::new(
        SuppliedRun::new(
            SuppliedLimits::default().with_conversion_work_units(0),
            Cancel::new(),
        )
        .unwrap(),
    );
    let stop = forms
        .read_canonical(&input, declared, 1, &run)
        .expect_err("conversion must be admitted before the additional tree exists");
    let super::ReadStop::Refusal(refusal) = stop else {
        panic!("typed conversion refusal")
    };
    let crate::spine::RunRefusal::Supplied(stop) = *refusal else {
        panic!("original supplied stop")
    };
    assert_eq!(stop.context.phase, SuppliedPhase::Conversion);
    assert_eq!(stop.context.parameter, Some(1));
    assert_eq!(
        stop.context.event,
        Some(filament_semantic_value::supplied_stop::SuppliedEvent::WitnessPreflight)
    );
    assert_eq!(stop.context.consumed, 0);
    assert_eq!(run.lock().unwrap().admission_spent(), 0);
    let allowed =
        std::sync::Mutex::new(SuppliedRun::new(SuppliedLimits::default(), Cancel::new()).unwrap());
    assert!(matches!(
        forms
            .read_canonical(
                &json!({"type":"sequence","elements":[{"type":"integer","value":"5"}]}),
                declared,
                1,
                &allowed
            )
            .unwrap(),
        Value::Collection(_)
    ));
}

/// Review FND-002: a genuine catalog obeys the caller rather than a hidden64.
#[test]
fn review_fix_codec_depth_policy_has_no_implicit_ceiling() {
    let fixture = fixture(None);
    let models = fixture._compiled.models.selected_models();
    let mut owner = super::NormalizationReferenceBudget::source(
        models,
        NormalizationChargePoint::ReferenceCatalog,
    );
    let catalog =
        ReferenceCatalog::from_checked_call(&fixture._compiled.package, models, &mut owner).unwrap();
    let codec = ReferenceCodec::for_checked_call(
        &catalog,
        &fixture._compiled.package,
        models,
        &fixture.objects,
    )
    .unwrap();
    let mut value = json!({"type":"integer","value":"5"});
    for _ in 0..100 {
        value = json!({"type":"sequence","elements":[value]});
    }
    let cancel = Cancel::new();
    let mut denied = ConversionWork::default();
    assert!(matches!(
        codec.encode_value(&value, &mut denied, &cancel, 63),
        Err(crate::ReferenceCodecError::Refused {
            reason: crate::ReferenceFailure::DepthLimit,
            ..
        })
    ));
    let mut allowed = ConversionWork::default();
    assert_eq!(
        codec
            .encode_value(&value, &mut allowed, &cancel, usize::MAX)
            .unwrap(),
        value
    );
}
