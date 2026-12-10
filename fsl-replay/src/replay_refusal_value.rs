// SPDX-License-Identifier: AGPL-3.0-or-later
//! The result values of a refused replay. The envelope types carry the
//! refusal's code and limit, not [`ReplayRefusal`], so the conversion belongs
//! to the rank that owns the refusal (ADR-039 criterion 2).

use fsl_semantics::model::observation::AdmissionFailure;
use ix_trace_rs::implements;

use crate::execute::ReplayRefusal;
use crate::proof_result::{InconclusiveCause, TerminalValue};

/// The cause of a refused replay: `replay_refused` with the refusal's code,
/// naming the cause and the setting when the run's `replay.input_bytes` bound
/// refused it (FR-940-AC-22).
impl From<&ReplayRefusal> for InconclusiveCause {
    #[implements("FR-940-AC-22")]
    fn from(refusal: &ReplayRefusal) -> Self {
        match refusal {
            ReplayRefusal::Request(crate::ReplayRequestRefusal::BoundExceeded(exceeded)) => {
                Self::ReplayRefusedAtBound {
                    code: refusal.code(),
                    cause: "input-bytes-exceeded",
                    setting: "replay.input_bytes",
                    exceeded: *exceeded,
                }
            }
            ReplayRefusal::Package(admission)
            | ReplayRefusal::PackageWithIdentity {
                refusal: admission, ..
            } => match admission.limit() {
                Some(limit) => Self::ReplayRefusedAtLimit {
                    code: refusal.code(),
                    limit: Box::new(limit),
                },
                None => Self::ReplayRefused(refusal.code()),
            },
            ReplayRefusal::Recompile {
                refusal: compile, ..
            } => match &**compile {
                crate::spine::CompileRefusal::Limit(limit) => Self::ReplayRefusedAtLimit {
                    code: refusal.code(),
                    limit: Box::new(limit.clone()),
                },
                _ => Self::ReplayRefused(refusal.code()),
            },
            _ => Self::ReplayRefused(refusal.code()),
        }
    }
}

/// ADR-013 C-09's replay-refusal row, for a refusal of a counterexample's E9
/// replay (a refusal after a backend run): `Inconclusive` with `ReplayRefused`
/// carrying the refusal's code, or [`TerminalValue::Failed`] when the refusal
/// is a fault ([`ReplayRefusal::Fault`], or [`ReplayRefusal::Admission`] with
/// [`AdmissionFailure::Fault`]), so a defect stays a tool failure. A refusal
/// before any backend run is no replay refusal: it settles `declined`
/// (FR-121).
impl From<&ReplayRefusal> for TerminalValue {
    #[implements("FR-121-AC-16")]
    fn from(refusal: &ReplayRefusal) -> Self {
        match refusal {
            ReplayRefusal::Fault(_) | ReplayRefusal::Admission(AdmissionFailure::Fault(_)) => {
                Self::Failed
            }
            _ => Self::Inconclusive(InconclusiveCause::from(refusal)),
        }
    }
}
