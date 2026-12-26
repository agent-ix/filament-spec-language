// SPDX-License-Identifier: AGPL-3.0-or-later
//! Caller-bounded admission of the package used by a temporal clause run.

use super::{stopped_disposition, ClauseDisposition, CompileRefusal, RunRefusal};
use filament_contract_model::{CheckedPackageEvidence, CheckedPackageV2};
use filament_semantic_value::catalog::InternalFault;
use fsl_eval::context::EvalContext;
use fsl_foundation::diagnostic::{LimitExceeded, Locus};
use fsl_foundation::source::provenance::RawSourceRef;
use fsl_foundation::Setting;
use fsl_package_base::V2ReadLimits;
use ix_trace_rs::implements;

/// The disposition for a refusal of the package's admission evidence. A limit
/// or a stop of the closure's reads keeps its own outcome; any other refusal
/// is a broken invariant, as the unit's compile admitted the same documents.
pub(super) fn evidence_failure(refusal: RunRefusal) -> ClauseDisposition {
    match refusal {
        RunRefusal::Compile(refusal) => ClauseDisposition::Compile(refusal),
        stop @ (RunRefusal::Cancelled(_) | RunRefusal::Stopped(_) | RunRefusal::KernelStop(_)) => {
            ClauseDisposition::ArgumentRefusal(Box::new(stop))
        }
        _ => ClauseDisposition::EvaluateFault(InternalFault::new(
            "FR-050",
            "checked-package-admission-evidence-is-retained",
        )),
    }
}

#[implements("FR-255-AC-16")]
#[implements("FR-096-AC-10")]
pub(super) fn read(
    bytes: &[u8],
    evidence: &CheckedPackageEvidence,
    limits: V2ReadLimits,
    identity: &RawSourceRef,
    ctx: &EvalContext<'_>,
) -> Result<Box<CheckedPackageV2>, Box<ClauseDisposition>> {
    let (_, storage) = limits.read_resources(ctx.bounds().cancel());
    fsl_package::admit_checked_package_with_evidence_bounded(
        bytes,
        evidence,
        limits,
        ctx.bounds(),
        &storage,
    )
        .map(Box::new)
        .map_err(|refusal| {
            if let Some(fsl_package::PackageAdmissionReaderFailure::Stopped(stop)) =
                refusal.reader_failure.as_deref()
            {
                return Box::new(
                    match LimitExceeded::of_storage_stop(Setting::I2ReadStorageBytes, stop) {
                        Some(limit) => ClauseDisposition::Compile(Box::new(CompileRefusal::Limit(limit))),
                        None => stopped_disposition(ctx, stop.clone()),
                    },
                );
            }
            if let Some(limit) = refusal.limit {
                let locus = match refusal.pointer {
                    Some(pointer) => match pointer.parse() {
                        Ok(pointer) => Some(Locus::Artifact {
                            identity: identity.clone(),
                            pointer,
                        }),
                        Err(_) => {
                            return Box::new(ClauseDisposition::EvaluateFault(InternalFault::new(
                                "I2",
                                "reader-limit-pointer-is-rfc6901",
                            )));
                        }
                    },
                    None => None,
                };
                return Box::new(ClauseDisposition::Compile(Box::new(CompileRefusal::Limit(
                    limit.at(locus),
                ))));
            }
            Box::new(ClauseDisposition::EvaluateFault(InternalFault::new(
                "FR-050",
                "emitted-checked-package-strict-read-admits",
            )))
        })
}
