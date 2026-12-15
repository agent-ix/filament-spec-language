// SPDX-License-Identifier: AGPL-3.0-or-later
//! A native consuming-use denial cannot retain a completed replay as evidence.

use super::*;
use filament_contract_model::{
    NativeJoinBudget, NativeJoinChargeKind, NativeJoinLocus, NativeJoinLocusSource,
};
use fsl_package_read::occurrence_source::UseSourceRefusal;
use ix_trace_rs::trace;

fn reproduced() -> ModelTraceReplayResult {
    ModelTraceReplayResult {
        settlement: ModelTraceObservation::Reproduced {
            value: ModelTraceValue::Truth(false),
            trace_position: Some(0),
        },
        hints: Vec::new(),
        terminals: Default::default(),
    }
}

#[test]
#[trace("FR-531-AC-69", "FR-1051-AC-41", "FR-1051-AC-43")]
fn consuming_use_denial_drops_reproduced_evidence_and_keeps_native_code_cause_and_locus() {
    for (kind, cause) in [
        (NativeJoinChargeKind::Work, "exhausted_work"),
        (NativeJoinChargeKind::Storage, "exhausted_storage"),
    ] {
        let mut budget = NativeJoinBudget::new(0, 0);
        let locus = NativeJoinLocus {
            source: NativeJoinLocusSource::Package,
            form: "consuming-use-control",
        };
        budget
            .accounted_charge(kind, 7, locus)
            .expect_err("the original ledger refuses its actual charge");
        let native = fsl_package_base::NativeRowError::from_budget(&budget).unwrap();
        let refusal = finish_own_use(Some(UseSourceRefusal::Native(native)), Ok(reproduced()))
            .expect_err("no completed replay or evidence survives the denial");
        assert_eq!(refusal.code(), Code::StageLimitExceeded);
        assert_eq!(refusal.cause(), Some(cause));
        assert_eq!(
            refusal.pointer().as_deref(),
            Some("/checked_term_data/use_locations")
        );
        let ReplayRefusal::ConsumingUse { failure } = refusal else {
            panic!("the consuming-use refusal remains native");
        };
        let UseSourceRefusal::Native(retained) = *failure else {
            panic!("the original native ledger denial remains intact");
        };
        assert_eq!(retained.denied(), native.denied());
        assert_eq!(retained.locus(), native.locus());
        assert_eq!(retained.configured_bound(), native.configured_bound());
    }
    assert!(matches!(
        finish_own_use(None, Ok(reproduced())).unwrap().settlement(),
        ModelTraceObservation::Reproduced {
            value: ModelTraceValue::Truth(false),
            ..
        }
    ));
}
