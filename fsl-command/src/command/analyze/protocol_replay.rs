// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fileless execution of one admitted linked FR-941 replay item.

use filament_exact::CancelCause;

use super::*;
use crate::command::poll_cancel;

struct FrozenSource {
    input: Box<AnalyzeInput>,
    selected: AdmittedSourceInputs,
    context: SourceCheckContext,
    sources: crate::Sources,
}

enum Admission {
    Source(Box<FrozenSource>),
    Open {
        request: Vec<u8>,
        cause: CancelCause,
    },
}

/// One source-backed finite replay item with its original clock and supplies.
/// Its worker never opens the request file or any selected dependent file.
pub struct PreparedProtocolReplay {
    admission: Admission,
    deadline: deadline::PreparedDeadline,
    input_bytes: usize,
}

/// Capture the native source, compile inputs and documents of one linked
/// `finite-replay` Analyze request, under an additional aggregate byte limit.
/// Repeated operands are read and charged in the ordinary native order.
///
/// # Errors
/// Returns the native admission error for an invalid request or selected input,
/// or a byte-limit error if the capture cannot fit under `input_bytes`.
#[implements("FR-1076-AC-3")]
pub fn prepare_protocol_replay(
    path: &Path,
    limits: RunLimits,
    input_bytes: usize,
    parent: &Cancel,
) -> std::result::Result<PreparedProtocolReplay, Box<RunError>> {
    let operation = fsl_replay::Operation::Analyze;
    let caller = CommandLimits::analyze();
    let family = super::super::request_shape::Family::Analyze;
    let row = Cancel::new();
    with_parent_cancel(parent, &row, || {
        with_route_deadline(
            &row,
            Duration::from_millis(limits.deadline_ms(caller.deadline_ms())),
            |deadline| {
                with_open_request(
                    operation,
                    path,
                    limits.request_bytes.min(input_bytes),
                    &row,
                    |directory, bytes| {
                        let captured = (|| {
                            deadline.shorten(deadline::request_milliseconds(bytes)?);
                            let capture = CaptureBudget {
                                maximum: input_bytes,
                                remaining: input_bytes - bytes.len(),
                            };
                            let bounds =
                                route_bounds(fsl_replay_base::limits::default_value_limits(), &row);
                            let Readout::Source(input, mut intake) = read_with_capture(
                                directory,
                                bytes,
                                limits,
                                &caller,
                                family,
                                &route_exec(&bounds),
                                Some(capture),
                            )?
                            else {
                                return Err(invalid(
                                    "program",
                                    "prepared finite replay requires a program source",
                                ));
                            };
                            let selected =
                                AdmittedSourceInputs::read(&input.compile, &mut intake, None)?;
                            let context = SourceCheckContext::from_intake(&intake);
                            let sources = crate::Sources::from_sources(intake.sources);
                            let used =
                                input_bytes - intake.capture.expect("bounded intake").remaining;
                            Ok((
                                Admission::Source(Box::new(FrozenSource {
                                    input,
                                    selected,
                                    context,
                                    sources,
                                })),
                                used,
                            ))
                        })();
                        let (admission, input_bytes) = captured.or_else(|cause| {
                            if is_interruption(&cause) {
                                if let Some(observed) = row.cause() {
                                    let mut request = decode(bytes, family)?;
                                    let engines = read_engine_set(request.engine_set.take())?;
                                    require_protocol_capture(&request, engines)?;
                                    return Ok((
                                        Admission::Open {
                                            request: bytes.to_vec(),
                                            cause: observed,
                                        },
                                        bytes.len(),
                                    ));
                                }
                            }
                            Err(cause)
                        })?;
                        Ok(PreparedProtocolReplay {
                            admission,
                            deadline: deadline.prepared(),
                            input_bytes,
                        })
                    },
                )
            },
        )
    })
}

impl PreparedProtocolReplay {
    /// The native request and selected byte occurrences retained at admission.
    pub fn input_bytes(&self) -> usize {
        self.input_bytes
    }

    /// Check the frozen source, replay its supplied document and validate the
    /// original native analyzer result in the calling thread.
    ///
    /// # Errors
    /// Returns the ordinary Analyze error if native settlement cannot produce
    /// a result document for the admitted request.
    pub fn execute(
        self,
        negotiate: &mut dyn Negotiate,
        parent: &Cancel,
    ) -> std::result::Result<RunResult, Box<RunError>> {
        self.with_result(negotiate, parent, |result| result)
    }

    pub(in crate::command) fn with_result<T>(
        self,
        negotiate: &mut dyn Negotiate,
        parent: &Cancel,
        finish: impl FnOnce(std::result::Result<RunResult, Box<RunError>>) -> T,
    ) -> T {
        let operation = fsl_replay::Operation::Analyze;
        let caller = CommandLimits::analyze();
        let options = ProviderOptions::default();
        let ledger = SettledLedger::default();
        self.deadline.run(|deadline| {
            let cancel = deadline.cancel();
            with_parent_cancel(parent, cancel, || {
                let executed = match self.admission {
                    Admission::Open { request, cause } => settle_unadmitted_analyze(
                        &request,
                        RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::Cancelled(
                            cause,
                        ))),
                        &ledger,
                        Vec::new(),
                        &options,
                        &caller,
                        cancel,
                    )
                    .map(Ok),
                    Admission::Source(source) => {
                        let FrozenSource {
                            input,
                            selected,
                            context,
                            sources,
                        } = *source;
                        engines_with(Vec::new(), &options).and_then(|engines| {
                            let open = OpenRequest::new(
                                input.items.as_deref(),
                                &engines,
                                &input.limits,
                                operation,
                            );
                            poll_cancel(cancel)
                                .and_then(|()| {
                                    run_admitted_input_with(
                                        *input,
                                        selected,
                                        &context,
                                        sources,
                                        &caller,
                                        negotiate,
                                        &engines,
                                        &options,
                                        cancel,
                                        deadline,
                                        operation,
                                        &ledger,
                                        |execution| execution.execute(),
                                    )
                                })
                                .or_else(|cause| {
                                    open.settle(cancel, cause, &ledger)
                                        .map(interrupted_analyze_result)
                                        .map(Ok)
                                })
                        })
                    }
                };
                finish(
                    executed
                        .map_err(|cause| RunError::unlocated(operation, cause))
                        .and_then(|result| result),
                )
            })
        })
    }
}

/// Relay the caller's first observed cause while native code holds its own
/// row-local handle. The relay never polls or cancels the parent itself.
fn with_parent_cancel<T>(parent: &Cancel, row: &Cancel, work: impl FnOnce() -> T) -> T {
    if let Some(cause) = parent.cause() {
        row.cancel(cause);
        return work();
    }
    std::thread::scope(|scope| {
        let (done, pending) = std::sync::mpsc::channel::<()>();
        scope.spawn(move || loop {
            if let Some(cause) = parent.cause() {
                row.cancel(cause);
                break;
            }
            match pending.recv_timeout(Duration::from_millis(1)) {
                Err(std::sync::mpsc::RecvTimeoutError::Timeout) => {}
                _ => break,
            }
        });
        let result = work();
        drop(done);
        if let Some(cause) = parent.cause() {
            row.cancel(cause);
        }
        result
    })
}
