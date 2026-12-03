// SPDX-License-Identifier: AGPL-3.0-or-later
//! Caller-bounded admission of the package used by a temporal clause run.

use super::{ClauseDisposition, CompileRefusal};
use filament_contract_model::{CheckedPackageEvidence, CheckedPackageV2};
use filament_semantic_value::catalog::InternalFault;
use fsl_package::V2ReadLimits;
use ix_trace_rs::implements;

#[implements("FR-255-AC-16")]
pub(super) fn read(
    bytes: &[u8],
    evidence: &CheckedPackageEvidence,
    limits: V2ReadLimits,
) -> Result<Box<CheckedPackageV2>, ClauseDisposition> {
    let mut budget = limits.native_join_budget();
    fsl_package::admit_checked_package_with_evidence(bytes, evidence, limits, &mut budget)
        .map(Box::new)
        .map_err(|refusal| match refusal.limit {
            Some(limit) => ClauseDisposition::Compile(Box::new(CompileRefusal::Limit(*limit))),
            None => ClauseDisposition::EvaluateFault(InternalFault::new(
                "FR-050",
                "emitted-checked-package-strict-read-admits",
            )),
        })
}
