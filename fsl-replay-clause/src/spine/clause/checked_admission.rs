// SPDX-License-Identifier: AGPL-3.0-or-later
//! Caller-bounded admission of the package used by a temporal clause run.

use super::{ClauseDisposition, CompileRefusal};
use filament_contract_model::{CheckedPackageEvidence, CheckedPackage as IrCheckedPackage};
use filament_semantic_value::catalog::InternalFault;
use fsl_foundation::diagnostic::Locus;
use fsl_foundation::source::provenance::RawSourceRef;
use fsl_package_base::V2ReadLimits;
use ix_trace_rs::implements;

#[implements("FR-255-AC-16")]
#[implements("FR-096-AC-10")]
pub(super) fn read(
    bytes: &[u8],
    evidence: &CheckedPackageEvidence,
    limits: V2ReadLimits,
    identity: &RawSourceRef,
) -> Result<Box<IrCheckedPackage>, Box<ClauseDisposition>> {
    let mut budget = limits.native_join_budget();
    fsl_package::admit_checked_package_with_evidence(bytes, evidence, limits, &mut budget)
        .map(Box::new)
        .map_err(|refusal| {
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
