// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg(test)]
use crate::proof_result::{Certification, ProofBasis, TerminalValue, UnavailabilityCause};
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};

pub fn owner(bytes: u64) -> OutputAdmission {
    OutputAdmission::new(OutputAdmissionLimits {
        work_units: 1024,
        output_bytes: bytes,
    })
}

pub fn original() -> TerminalValue {
    TerminalValue::Unsupported(UnavailabilityCause::RecoveryView {
        predicate: "original-owned-recovery-predicate".repeat(16),
    })
}

pub fn uncertified_proof() -> TerminalValue {
    TerminalValue::Proved {
        basis: ProofBasis::Reduced {
            reductions: vec![
                crate::model_check::outcome::AppliedReduction::PartialOrder {
                    proviso: crate::model_check::outcome::Proviso::BreadthFirstRevisit,
                },
            ],
        },
        certification: Certification::Uncertified,
    }
}

pub fn reduction_buffer(
    value: &TerminalValue,
) -> *const crate::model_check::outcome::AppliedReduction {
    let Some(ProofBasis::Reduced { reductions }) = value.proof_basis() else {
        panic!("the original proof keeps its reduced basis")
    };
    reductions.as_ptr()
}
