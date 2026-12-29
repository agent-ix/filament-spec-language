// SPDX-License-Identifier: AGPL-3.0-or-later
//! Separate compiled native model explorer provider for EN-1.

mod compile;
mod frame_candidates;
mod odometer;
mod provider;
mod relation;
mod scalar;
mod verifier;

pub use provider::PreparedNativeModel;
pub use verifier::{NativeModelProviderError, NativeModelVerifier};

use fsl_eval::simulation::NativeKernelCompileError;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum CompileError {
    Target,
    Declare,
    Define,
    Finalize,
    Abi,
    MalformedIr,
    Allocation,
    PreparationStopped,
}

impl From<CompileError> for NativeKernelCompileError {
    fn from(error: CompileError) -> Self {
        match error {
            CompileError::Target => Self::Target,
            CompileError::MalformedIr | CompileError::Abi => Self::MalformedIr,
            CompileError::PreparationStopped => Self::PreparationStopped,
            CompileError::Declare
            | CompileError::Define
            | CompileError::Finalize
            | CompileError::Allocation => Self::Backend,
        }
    }
}

/// Safe compiler for the complete v1 packed native-model profile.
#[derive(Clone, Copy, Debug, Default)]
pub struct NativeModelCompiler;
