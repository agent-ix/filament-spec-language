// SPDX-License-Identifier: AGPL-3.0-or-later
//! Resolve the command's linked engines before any provider is started.
use std::path::{Path, PathBuf};

use fsl_eval::execution::SuppliedBackends;
use fsl_replay::ExecutionBackendChoice;
use ix_trace_rs::implements;

use super::{request_shape, IntakeLimitKind, Result, RunCause, RunError, RunLimits};

struct AdmittedInput {
    path: PathBuf,
    bytes: Vec<u8>,
}

/// The linked implementation and, for a compiled call, the exact input
/// admitted before starting providers.
pub struct LinkedExecution {
    backend: ExecutionBackendChoice,
    implementations: SuppliedBackends<'static>,
    input: Option<AdmittedInput>,
}

impl LinkedExecution {
    /// Borrow this selection for [`super::RunRequest::execution`].
    #[implements("FR-296-AC-7", "FR-296-AC-8")]
    pub fn execution(&self) -> RunExecution<'_> {
        RunExecution {
            backend: self.backend,
            implementations: &self.implementations,
            input: self.input.as_ref(),
        }
    }
}

/// A caller-selected execution backend and the implementations supplied to it.
#[derive(Clone, Copy)]
pub struct RunExecution<'a> {
    pub(super) backend: ExecutionBackendChoice,
    pub(super) implementations: &'a SuppliedBackends<'a>,
    input: Option<&'a AdmittedInput>,
}

impl<'a> RunExecution<'a> {
    /// Select a caller-supplied implementation, checked by [`super::run`].
    #[implements("FR-296-AC-4")]
    pub fn supplied(
        backend: ExecutionBackendChoice,
        implementations: &'a SuppliedBackends<'a>,
    ) -> Self {
        Self {
            backend,
            implementations,
            input: None,
        }
    }

    #[implements("FR-296-AC-2", "FR-296-AC-6", "FR-296-AC-8")]
    pub(super) fn check_supply(self) -> Result<()> {
        self.implementations
            .member(self.backend)
            .map(|_| ())
            .map_err(|entry| {
                RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::Unsupported(entry)))
            })
    }
}

pub(super) fn unlocated(cause: RunCause) -> Box<RunError> {
    Box::new(RunError::new(cause, crate::Sources::default()))
}

/// Resolve the linked backend before reading other inputs or configuring
/// providers. The interpreter accepts every existing run route. JIT retains
/// the bounded source-call document so a later file change cannot redirect it.
///
/// # Errors
///
/// An unavailable selection, an unsupported route, or a request intake error.
#[implements("FR-296-AC-7", "FR-296-AC-8")]
pub fn preflight_execution(
    backend: ExecutionBackendChoice,
    path: &Path,
    limits: RunLimits,
) -> std::result::Result<LinkedExecution, Box<RunError>> {
    let mut linked = LinkedExecution {
        backend,
        implementations: SuppliedBackends {
            aot: None,
            jit: Some(&fsl_jit::Jit),
        },
        input: None,
    };
    linked.execution().check_supply().map_err(unlocated)?;
    if backend != ExecutionBackendChoice::Interpreter {
        let bytes = super::read_request(path, limits.request_bytes)?;
        super::runtime_sources::validate_bytes(&bytes).map_err(unlocated)?;
        request_shape::admit(request_shape::Family::Run, &bytes).map_err(unlocated)?;
        request_shape::require_source_call(backend, &bytes).map_err(unlocated)?;
        linked.input = Some(AdmittedInput {
            path: path.to_owned(),
            bytes,
        });
    }
    Ok(linked)
}

#[implements("FR-296-AC-8")]
pub(super) fn with_input<T>(
    execution: Option<RunExecution<'_>>,
    path: &Path,
    maximum: usize,
    action: impl FnOnce(&Path, &[u8]) -> Result<T>,
) -> std::result::Result<T, Box<RunError>> {
    let Some(input) = execution.and_then(|selection| selection.input) else {
        return super::with_request_limits(path, maximum, |directory, bytes| {
            request_shape::admit(request_shape::Family::Run, bytes)?;
            if let Some(selected) = execution
                .filter(|selection| selection.backend != ExecutionBackendChoice::Interpreter)
            {
                request_shape::require_source_call(selected.backend, bytes)?;
            }
            action(directory, bytes)
        });
    };
    if input.path != path {
        return Err(unlocated(RunCause::ClauseRequest {
            member: "path".to_owned(),
            reason: "run path differs from the preflight request".to_owned(),
        }));
    }
    if input.bytes.len() > maximum {
        return Err(unlocated(RunCause::Limit(IntakeLimitKind::RequestBytes {
            maximum,
        })));
    }
    action(path.parent().unwrap_or(Path::new(".")), &input.bytes).map_err(unlocated)
}
