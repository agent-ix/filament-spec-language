// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg(test)]
use filament_exact::{StorageBudget, StorageClass};
use fsl_replay_base::model_check::outcome::{AppliedReduction, Proviso};
use fsl_replay_base::proof_result::{
    Certification, ProofBasis, TerminalValue, UnavailabilityCause,
};

pub fn storage(bytes: u64) -> StorageBudget {
    StorageBudget::new(StorageClass::Builder, bytes)
}

pub fn original() -> TerminalValue {
    TerminalValue::Unsupported(UnavailabilityCause::RecoveryView {
        predicate: "original-owned-recovery-predicate".repeat(16),
    })
}

pub fn uncertified_proof() -> TerminalValue {
    TerminalValue::Proved {
        basis: ProofBasis::Reduced {
            reductions: vec![AppliedReduction::PartialOrder {
                proviso: Proviso::BreadthFirstRevisit,
            }],
        },
        certification: Certification::Uncertified,
    }
}

pub fn reduction_buffer(value: &TerminalValue) -> *const AppliedReduction {
    let Some(ProofBasis::Reduced { reductions }) = value.proof_basis() else {
        panic!("the original proof keeps its reduced basis")
    };
    reductions.as_ptr()
}
