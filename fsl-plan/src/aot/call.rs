// SPDX-License-Identifier: AGPL-3.0-or-later
//! Rust entry into an emitted function over the same checked evaluation seam.

use filament_eval::{CallFailure, Evaluation, FrameRecord};
use filament_exact::{Integer, Stop, Value};
use filament_semantic_value::call::InputRefusal;
use filament_semantic_value::catalog::InternalFault;
use fsl_eval::execution::PreparedCall;
use fsl_eval::value::{admit_arguments, reader_callable_parameters};
use ix_trace_rs::implements;

use crate::analysis::analysis;
use crate::executor::{admit_live_frame, frame_occurrences, Executor};
use crate::{FunctionId, Rep};

use super::evaluation::{copy_result, finish, stopped_before_entry, Returned};
use super::runtime::Authority;
use super::{ExecutionHalt, RuntimePlan};

impl RuntimePlan<'_> {
    /// Execute the compiled Rust body for a selected checked function.
    ///
    /// The generated callback receives the entry function, already admitted
    /// register words and safe executor state. The outcome is the common
    /// prepared-call result, including exact values, stops and losses.
    #[implements("FR-1059-AC-3")]
    pub fn call_function(
        &self,
        selection: usize,
        request: PreparedCall<'_, '_>,
        body: impl FnOnce(
            FunctionId,
            &Self,
            &mut Executor<'_, '_>,
            &[i64],
        ) -> Result<i64, ExecutionHalt>,
    ) -> Result<Evaluation, CallFailure> {
        let PreparedCall {
            entry,
            arguments,
            environment,
            limits,
            ctx,
            run,
            cancel,
        } = request;
        if let Some(cause) = cancel.cause() {
            return Err(CallFailure::Cancelled(cause));
        }
        let name = entry.render_double_colon();
        let unknown = || InputRefusal::UnknownFunction(name.clone());
        let entry = self
            .projection
            .entries()
            .nth(selection)
            .ok_or_else(unknown)?;
        let function = self
            .projection
            .functions()
            .get(entry.0)
            .ok_or_else(|| fault("aot-entry-index"))?;
        let identity = self
            .identities
            .get(entry.0)
            .ok_or_else(|| fault("aot-function-identity"))?;
        let reader_parameters;
        let parameters = match &self.authority {
            Authority::Source(graph) => {
                let checked = graph
                    .checked()
                    .functions()
                    .callable(&name)
                    .ok_or_else(unknown)?;
                if identity.as_ref() != Some(checked.identity()) {
                    return Err(unknown().into());
                }
                checked.parameters()
            }
            Authority::Reader { selected, .. } => {
                if name != selected.name || identity.as_ref() != Some(selected.node) {
                    return Err(unknown().into());
                }
                reader_parameters = reader_callable_parameters(selected.parameters, ctx)?;
                reader_parameters.as_slice()
            }
        };
        admit_arguments(
            parameters,
            arguments,
            environment,
            self.authority.types(),
            run,
            ctx.bounds(),
            ctx.builder(),
        )?;
        let values: Vec<&Value> = arguments.iter().collect();
        let needed = match frame_occurrences(&values, ctx) {
            Ok(needed) => needed,
            Err(stop) => return stopped_before_entry(stop, &function.location, ctx, 0),
        };
        let session = limits.session;
        let live = match admit_live_frame(session.held, needed, session.live_occurrences) {
            Ok(live) => live,
            Err(stop) => return stopped_before_entry(stop, &function.location, ctx, session.held),
        };
        let base = ctx.frame_height();
        ctx.push_frame(FrameRecord {
            callee: identity.clone(),
            site: None,
        });
        let mut state = match self.authority {
            Authority::Source(graph) => Executor::new(
                ctx,
                graph,
                Some(environment),
                live,
                session.live_occurrences,
            ),
            Authority::Reader { world, .. } => Executor::new_reader(
                ctx,
                world,
                Some(environment),
                live,
                session.live_occurrences,
            ),
        };
        let result = (|| {
            let words = parameters
                .iter()
                .zip(arguments)
                .enumerate()
                .map(|(parameter, ((_, kind), value))| {
                    argument(&mut state, parameter, Rep::for_type(kind), value)
                })
                .collect::<Result<Vec<_>, _>>()?;
            let returned = body(entry, self, &mut state, &words);
            state
                .unwind_calls()
                .map_err(|invariant| fault(invariant.invariant()))?;
            let returned = match returned {
                Ok(word) => Ok(copy_word(&state, function.result, word)?),
                Err(halt) => Err(halt),
            };
            let peak = state.peak_live_occurrences;
            let losses = state.take_losses();
            finish(returned, &function.location, losses, peak)
        })();
        drop(state);
        while ctx.frame_height() > base {
            ctx.pop_frame();
        }
        result
    }
}

fn argument(
    state: &mut Executor<'_, '_>,
    parameter: usize,
    kind: Option<Rep>,
    value: &Value,
) -> Result<i64, CallFailure> {
    match (kind, value) {
        (Some(Rep::Boolean), Value::Boolean(value)) => Ok(i64::from(*value)),
        (Some(Rep::Int { .. }), Value::Integer(value)) => analysis()
            .to_i64(value)
            .ok_or_else(|| fault("aot-integer-argument")),
        (Some(Rep::Handle), value) => state.store_value(value).map_err(|stop| match stop {
            Stop::Cancelled { cause } => CallFailure::Cancelled(cause),
            stop => CallFailure::Storage { parameter, stop },
        }),
        (None, _) => Ok(0),
        _ => Err(fault("aot-argument-kind")),
    }
}

fn copy_word(state: &Executor<'_, '_>, kind: Rep, word: i64) -> Result<Returned, CallFailure> {
    let exec = state.exec();
    let result = copy_result(exec.bounds().cancel(), || match kind {
        Rep::Boolean if matches!(word, 0 | 1) => Ok(Some(Value::Boolean(word != 0))),
        Rep::Boolean => Ok(None),
        Rep::Int { low, high } if (low..=high).contains(&word) => {
            Ok(Some(Value::Integer(Integer::from(word))))
        }
        Rep::Int { .. } => Ok(None),
        Rep::Handle => state
            .value(word)
            .map(|value| value.checked_copy(exec.bounds(), exec.builder()))
            .transpose(),
    });
    match result {
        Ok(Some(value)) => Ok(Ok(value)),
        Ok(None) => Err(fault("aot-result-representation")),
        Err(stop) => {
            let record = state.stop_record(Some(&stop));
            Ok(Err((stop, record)))
        }
    }
}

fn fault(invariant: &'static str) -> CallFailure {
    CallFailure::Fault(InternalFault::new("FR-1059", invariant))
}
