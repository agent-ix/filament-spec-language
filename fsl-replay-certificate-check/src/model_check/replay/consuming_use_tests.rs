// SPDX-License-Identifier: AGPL-3.0-or-later
//! A native consuming-use denial cannot retain a completed replay as evidence.

use super::*;
use filament_contract_model::{NativeJoinLocus, NativeJoinLocusSource};
use filament_exact::{LimitKind, Needed, Stop};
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
    for limit in [LimitKind::IntegerBits, LimitKind::TextInputBytes] {
        let stop = Stop::ValueLimit {
            limit,
            bound: 0,
            needed: Needed::Exact(1),
        };
        let locus = NativeJoinLocus {
            source: NativeJoinLocusSource::Package,
            form: "consuming-use-control",
        };
        let native = fsl_package_base::NativeRowError::stopped(stop.clone(), locus);
        let refusal = finish_own_use(Some(UseSourceRefusal::Native(native)), Ok(reproduced()))
            .expect_err("no completed replay or evidence survives the denial");
        assert_eq!(refusal.code(), Code::StageLimitExceeded);
        assert_eq!(refusal.cause(), Some("insufficient-next-charge"));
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
        assert_eq!(retained.stop(), Some(&stop));
        assert_eq!(retained.locus(), Some(locus));
    }
    assert!(matches!(
        finish_own_use(None, Ok(reproduced())).unwrap().settlement(),
        ModelTraceObservation::Reproduced {
            value: ModelTraceValue::Truth(false),
            ..
        }
    ));
}
