// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned requests for the probability command's two compile routes.
//! Only rank 3 can open a pending request. Its producer implementation in
//! source_replay binds the writer and can never choose the verdict.

use ix_trace_rs::implements;
mod source;

pub use crate::certificate::source::SourcePhase;
use fsl_replay_certificate_check::probability_certificate::ProbabilitySourceError;
use fsl_replay_spine::spine::{CheckSubject, CheckedUnit, FrontEndFailure, UnitCheckOptions};
pub use source::{
    check_probability_certificate_package, check_probability_certificate_source,
    CompiledProbability, ProbabilityPreparation,
};
pub(crate) use source::{check_recompiled, prepare_package, ProbabilityInputs, ProbabilityRoute};

/// An opaque, single-use compilation. The launcher can run it or drop it.
/// It cannot choose a writer, inject an encoder or recover the receiving slot.
///
/// ```compile_fail,E0061
/// use fsl_replay_engine::probability_certificate::ProbabilityWork;
/// fn replace_bytes(work: ProbabilityWork<'_, '_>) { work.compile(|| Vec::<u8>::new()); }
/// ```
///
/// ```compile_fail,E0107
/// use fsl_replay_engine::probability_certificate::ProbabilityWork;
/// fn replace_writer(work: ProbabilityWork<'_, '_>) { work.compile::<()>(); }
/// ```
///
/// ```compile_fail,E0616
/// use fsl_replay_engine::probability_certificate::ProbabilityWork;
/// fn extract_request(work: ProbabilityWork<'_, '_>) { let _ = work.0; }
/// ```
pub struct ProbabilityWork<'slot, 'request>(pub(crate) ProbabilityTask<'slot, 'request>);

pub(crate) enum ProbabilityTask<'slot, 'request> {
    Certificate {
        request: Box<ProbabilityPreparation<'request>>,
        reply: &'slot mut Option<Result<CompiledProbability<'request>, ProbabilitySourceError>>,
    },
    Kernel {
        subject: CheckSubject<'request>,
        options: Box<UnitCheckOptions<'request>>,
        reply: &'slot mut Option<Result<CheckedUnit, FrontEndFailure>>,
    },
}

impl<'slot, 'request> ProbabilityWork<'slot, 'request> {
    /// Pair an admitted request with the checker’s reply slot.
    #[implements("FR-282-AC-20")]
    pub fn certificate(
        request: ProbabilityPreparation<'request>,
        reply: &'slot mut Option<Result<CompiledProbability<'request>, ProbabilitySourceError>>,
    ) -> Self {
        *reply = None;
        Self(ProbabilityTask::Certificate {
            request: Box::new(request),
            reply,
        })
    }

    /// Keep the source and the checker’s exact kernel options together.
    #[implements("FR-875-AC-9", "FR-875-AC-10")]
    pub fn kernel(
        subject: CheckSubject<'request>,
        options: UnitCheckOptions<'request>,
        reply: &'slot mut Option<Result<CheckedUnit, FrontEndFailure>>,
    ) -> Self {
        *reply = None;
        Self(ProbabilityTask::Kernel {
            subject,
            options: Box::new(options),
            reply,
        })
    }
}
