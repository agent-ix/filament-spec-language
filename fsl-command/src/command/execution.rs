// SPDX-License-Identifier: AGPL-3.0-or-later
//! Resolve the command's linked engines before any provider is started.
use std::path::{Path, PathBuf};
use std::time::Duration;

use filament_exact::Cancel;
use fsl_eval::execution::SuppliedBackends;
use fsl_replay::ExecutionBackendChoice;
use ix_trace_rs::implements;

use super::analyze::deadline::{self, RouteDeadline};
use super::{
    request_shape, IntakeLimitKind, RequestOverrides, Result, RunCause, RunError, RunLimits,
};

struct AdmittedInput {
    path: PathBuf,
    bytes: Vec<u8>,
}

/// The linked implementation and the request bytes admitted before starting
/// providers.
pub struct LinkedExecution<'a> {
    backend: ExecutionBackendChoice,
    implementations: SuppliedBackends<'static>,
    input: Option<AdmittedInput>,
    deadline: RouteDeadline<'a>,
}

impl LinkedExecution<'_> {
    /// Borrow this selection for [`super::RunRequest::execution`].
    #[implements("FR-296-AC-7", "FR-296-AC-8")]
    pub fn execution(&self) -> RunExecution<'_> {
        RunExecution {
            backend: self.backend,
            implementations: &self.implementations,
            input: self.input.as_ref(),
            deadline: Some(&self.deadline),
        }
    }
}

/// A caller-selected execution backend and the implementations supplied to it.
#[derive(Clone, Copy)]
pub struct RunExecution<'a> {
    pub(super) backend: ExecutionBackendChoice,
    pub(super) implementations: &'a SuppliedBackends<'a>,
    input: Option<&'a AdmittedInput>,
    pub(super) deadline: Option<&'a RouteDeadline<'a>>,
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
            deadline: None,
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

#[implements("FR-287-AC-15")]
fn before_admission(cause: RunCause) -> Box<RunError> {
    RunError::unlocated(fsl_replay::Operation::Execute, cause)
}

#[implements("FR-287-AC-15")]
fn read_run_input(
    path: &Path,
    maximum: usize,
    family: request_shape::Family,
    cancel: &filament_exact::Cancel,
) -> std::result::Result<(Vec<u8>, fsl_replay::Operation), Box<RunError>> {
    let bytes = super::read_request(fsl_replay::Operation::Execute, path, maximum, cancel)?;
    super::runtime_sources::validate_bytes(&bytes).map_err(before_admission)?;
    let operation = request_shape::admit(family, &bytes).map_err(before_admission)?;
    Ok((bytes, operation))
}

/// Resolve the linked backend before reading other inputs or configuring
/// providers. The interpreter accepts every existing run route. JIT admits
/// only a source call. Both retain the bounded request document so later
/// provider setup cannot change the request or extend its deadline.
///
/// # Errors
///
/// An unavailable selection, an unsupported route, or a request intake error.
#[implements("FR-296-AC-7", "FR-296-AC-8")]
#[implements("FR-287-AC-15")]
pub fn preflight_execution<'a>(
    backend: ExecutionBackendChoice,
    path: &Path,
    limits: RunLimits,
    cancel: &'a Cancel,
) -> std::result::Result<LinkedExecution<'a>, Box<RunError>> {
    preflight_execution_with_overrides(backend, path, limits, &RequestOverrides::default(), cancel)
}

/// Select a linked backend with the operation's configured finite default.
/// Use the same overrides for the subsequent run so preflight inherits the
/// caller's selected deadline before it admits inputs or starts providers.
pub fn preflight_execution_with_overrides<'a>(
    backend: ExecutionBackendChoice,
    path: &Path,
    limits: RunLimits,
    overrides: &RequestOverrides<'_>,
    cancel: &'a Cancel,
) -> std::result::Result<LinkedExecution<'a>, Box<RunError>> {
    let mut linked = LinkedExecution {
        backend,
        implementations: SuppliedBackends {
            aot: None,
            jit: Some(&fsl_jit::Jit),
        },
        input: None,
        deadline: RouteDeadline::start(
            cancel,
            Duration::from_millis(limits.deadline_ms(overrides.deadline_ms())),
        ),
    };
    linked.deadline.poll();
    super::poll_input_cancel(cancel, path).map_err(before_admission)?;
    linked
        .execution()
        .check_supply()
        .map_err(before_admission)?;
    let (bytes, operation) = if backend == ExecutionBackendChoice::Interpreter {
        let operation = fsl_replay::Operation::Execute;
        (
            super::read_request(operation, path, limits.request_bytes, cancel)?,
            operation,
        )
    } else {
        let (bytes, operation) = read_run_input(
            path,
            limits.request_bytes,
            request_shape::Family::Run,
            cancel,
        )?;
        request_shape::require_source_call(backend, &bytes)
            .map_err(|cause| RunError::unlocated(operation, cause))?;
        (bytes, operation)
    };
    linked.deadline.shorten(
        deadline::request_milliseconds(&bytes)
            .map_err(|cause| RunError::unlocated(operation, cause))?,
    );
    super::poll_input_cancel(cancel, path)
        .map_err(|cause| RunError::unlocated(operation, cause))?;
    linked.input = Some(AdmittedInput {
        path: path.to_owned(),
        bytes,
    });
    linked.deadline.poll();
    super::poll_input_cancel(cancel, path).map_err(before_admission)?;
    Ok(linked)
}

/// Bind failures before admission to run, and later failures to the route
/// selected by the same bytes passed to the command reader.
#[implements("FR-287-AC-15")]
pub(super) fn with_run_input<T>(
    path: &Path,
    maximum: usize,
    family: request_shape::Family,
    cancel: &filament_exact::Cancel,
    action: impl FnOnce(&Path, &[u8], &mut fsl_replay::Operation) -> Result<T>,
) -> std::result::Result<T, Box<RunError>> {
    let (bytes, mut operation) = read_run_input(path, maximum, family, cancel)?;
    action(
        path.parent().unwrap_or(Path::new(".")),
        &bytes,
        &mut operation,
    )
    .map_err(|cause| RunError::unlocated(operation, cause))
}

#[implements("FR-296-AC-8")]
#[implements("FR-287-AC-15")]
pub(super) fn with_input<T>(
    execution: Option<RunExecution<'_>>,
    path: &Path,
    maximum: usize,
    cancel: &filament_exact::Cancel,
    action: impl FnOnce(&Path, &[u8], &mut fsl_replay::Operation) -> Result<T>,
) -> std::result::Result<T, Box<RunError>> {
    let Some(bytes) = retained_input(execution, path, maximum, fsl_replay::Operation::Execute)?
    else {
        return with_run_input(
            path,
            maximum,
            request_shape::Family::Run,
            cancel,
            |directory, bytes, operation| {
                if let Some(selected) = execution
                    .filter(|selection| selection.backend != ExecutionBackendChoice::Interpreter)
                {
                    request_shape::require_source_call(selected.backend, bytes)?;
                }
                action(directory, bytes, operation)
            },
        );
    };
    super::runtime_sources::validate_bytes(bytes).map_err(before_admission)?;
    let mut operation =
        request_shape::admit(request_shape::Family::Run, bytes).map_err(before_admission)?;
    action(
        path.parent().unwrap_or(Path::new(".")),
        bytes,
        &mut operation,
    )
    .map_err(|cause| RunError::unlocated(operation, cause))
}

pub(super) fn retained_input<'a>(
    execution: Option<RunExecution<'a>>,
    path: &Path,
    maximum: usize,
    operation: fsl_replay::Operation,
) -> std::result::Result<Option<&'a [u8]>, Box<RunError>> {
    let Some(input) = execution.and_then(|selection| selection.input) else {
        return Ok(None);
    };
    if input.path != path {
        return Err(RunError::unlocated(
            operation,
            RunCause::ClauseRequest {
                member: "path".to_owned(),
                reason: "run path differs from the preflight request".to_owned(),
            },
        ));
    }
    if input.bytes.len() > maximum {
        return Err(RunError::unlocated(
            operation,
            RunCause::Limit(IntakeLimitKind::RequestBytes { maximum }),
        ));
    }
    Ok(Some(&input.bytes))
}
