// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-357: [`replay_operator_parity`], the replay facade's entry for an
//! operator-level scalar-parity claim.
//!
//! The request carries the original proving context: the package's
//! package name, sources and byte provision, as the call site of the
//! enclosing function (which may be non-`Boolean`) named them. The replay
//! recompiles that source by FR-098's rules, and
//! requires the claim's scalar node to lie in the enclosing function's body
//! and to be an application of the claim's operator. It never selects a function: no synthetic predicate or
//! function obligation stands in for the operator.

use super::ScalarIdentityMismatch;
use fsl_semantics::model::intake::ModelPackageInput;

use super::parity_identity::{parity_obligation, Domain, ParityArgument, ParityPreimage};
use super::scalar_site::{applies, check_node_operands, in_body};
use super::{
    function_target, lookup, recompile_under_published_limits, request_limits, ReplayRefusal,
};
use crate::scalar::{
    evaluated, scalar_agreement, Evaluated, GeneratedFault, NativeOutcome, OperandRefusal,
    OperatorClaim, OperatorIdentity, ScalarClaim, ScalarOperation, ScalarOutcome,
};
use filament_exact::{
    divide, evaluate_integer_arithmetic, modulo, Bounds, Cancel, DivisionMember, Integer,
    IntegerArithmetic, IntegerDomain, Outcome, Refusal, SemanticStop, Stop, StorageBudget, Value,
};
use filament_semantic_value::catalog::InternalFault;
use fsl_eval::context::EvalContext;
use fsl_foundation::stop_record::StopRecord;
use fsl_package_base::ObligationIdentity;
use fsl_replay_base::bounds::ReplayLimits;
use fsl_replay_base::proof_result::scalar_agreement::ScalarAgreement;
use fsl_replay_base::proof_result::{InconclusiveCause, TerminalValue};
use fsl_replay_base::result::terminal_data::IncompleteCause;
use fsl_replay_base::target::ReplayEntry;
use fsl_replay_certificate_check::request::decoder::ReplayRequestWire;
use fsl_replay_certificate_check::request::ReplayRequest;
use ix_trace_rs::implements;

/// What an operator-level replay found. None of these is a `Refuted`
/// result.
#[derive(Debug)]
pub enum OperatorParityResult {
    /// The exact outcome and the generated one differ on the proof
    /// projection: a lowering defect, a generator fault
    /// (`TerminalValue::Failed`).
    Diverged {
        /// The exact outcome.
        exact: ScalarOutcome,
        /// The generated outcome, on the proof projection.
        generated: ScalarOutcome,
    },
    /// The exact outcome equals the generated one: the counterexample does
    /// not reproduce, which is `inconclusive` with
    /// `InconclusiveCause::ScalarAgrees`, a harness defect.
    Agrees {
        /// The claim and the outcome both sides reached.
        agreement: ScalarAgreement,
    },
    /// The native run was incomplete or failed: a generated-artifact fault
    /// (`TerminalValue::Failed`), settled without any comparison.
    GeneratedFault(GeneratedFault),
    /// An operand is outside its range, so no outcome is compared.
    RefusedInput(OperandRefusal),
    /// The exact evaluation stopped at a value limit or cancellation before
    /// it produced an outcome.
    Incomplete(Box<StopRecord>),
    /// The proving context did not recompile to the claim's package, or the
    /// claim's node or operator is not that package's: refused before any
    /// evaluation, as FR-098's identity checks refuse.
    Refused(Box<ReplayRefusal>),
}

/// What an operator-level replay settled, with the full claim identity
/// carried through unchanged on every outcome, a refusal included.
#[derive(Debug)]
pub struct OperatorParityReport {
    claim: OperatorIdentity,
    result: OperatorParityResult,
}

impl OperatorParityReport {
    pub(crate) fn new(claim: OperatorIdentity, result: OperatorParityResult) -> Self {
        Self { claim, result }
    }

    /// The claim identity the request and claim carried: the obligation,
    /// scalar node, operator, operands with their ranges, result range,
    /// limits and generated outcome. A consumer checks `claim()` equals the
    /// claim it sent.
    pub fn claim(&self) -> &OperatorIdentity {
        &self.claim
    }

    /// The obligation identity the request carried.
    pub fn obligation(&self) -> ObligationIdentity {
        self.claim.obligation.clone()
    }

    /// What the replay found.
    pub fn result(&self) -> &OperatorParityResult {
        &self.result
    }

    /// The terminal value this report settles ([`OperatorParityResult::into_terminal_value`]).
    pub fn into_terminal_value(self) -> TerminalValue {
        self.result.into_terminal_value()
    }
}

impl OperatorParityResult {
    /// The terminal value this result settles: `Failed` for a divergence or
    /// a generated-artifact fault, `Inconclusive(ScalarAgrees)` for an
    /// agreement, `Inconclusive(ReplayRefused)` with `invalid_runtime_input`
    /// for a refused operand and `Incomplete` for a reached limit.
    pub fn into_terminal_value(self) -> TerminalValue {
        match self {
            Self::Diverged { .. } | Self::GeneratedFault(_) => TerminalValue::Failed,
            Self::Agrees { agreement, .. } => {
                TerminalValue::Inconclusive(InconclusiveCause::ScalarAgrees(agreement))
            }
            Self::RefusedInput(refusal) => {
                TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(refusal.code()))
            }
            Self::Incomplete(_) => TerminalValue::Incomplete(IncompleteCause::ResourceExhausted),
            Self::Refused(refusal) => TerminalValue::from(&*refusal),
        }
    }
}

/// The comparison of an operator-level claim, once its proving context is
/// admitted. Each operand is admitted against its range first (a miss is
/// [`OperatorParityResult::RefusedInput`], with nothing evaluated); the
/// filament-exact operator then runs on the operands under the claim's limits,
/// with `result_range` as its result bound, and its outcome is compared with
/// the generated one on the proof projection.
///
/// The only `Err` is a broken filament-exact invariant.
#[implements(
    "FR-357-AC-7",
    "FR-357-AC-8",
    "FR-357-AC-9",
    "FR-357-AC-10",
    "FR-357-AC-21"
)]
fn compare(
    claim: &OperatorIdentity,
    ctx: &EvalContext<'_>,
) -> Result<OperatorParityResult, ReplayRefusal> {
    let generated = match &claim.generated {
        NativeOutcome::Completed(value) => {
            let value = value
                .checked_copy(ctx.bounds(), ctx.builder())
                .map_err(|stop| super::stop_refusal(ctx, stop))?;
            Some(ScalarOutcome::Value(Box::new(Value::Integer(value))))
        }
        // Domain refusal payloads are projected after operand admission.
        NativeOutcome::RefusedOutOfRange
        | NativeOutcome::DivisionOutOfDomain { .. }
        | NativeOutcome::ModuloOutOfDomain { .. } => None,
        NativeOutcome::Undefined => Some(ScalarOutcome::Undefined),
        NativeOutcome::Incomplete => {
            return Ok(OperatorParityResult::GeneratedFault(
                GeneratedFault::Incomplete,
            ))
        }
        NativeOutcome::ExecutionFault => {
            return Ok(OperatorParityResult::GeneratedFault(
                GeneratedFault::ExecutionFault,
            ))
        }
    };
    let (first, second) = claim.operation.operands();
    for (index, operand) in std::iter::once(first).chain(second).enumerate() {
        if !operand.admitted() {
            return Ok(OperatorParityResult::RefusedInput(OperandRefusal { index }));
        }
    }
    let generated = match generated {
        Some(outcome) => outcome,
        None if claim.native_domain_refusal_matches() => ScalarOutcome::OutOfRange,
        None => {
            return Ok(OperatorParityResult::GeneratedFault(
                GeneratedFault::ExecutionFault,
            ))
        }
    };
    // The claim's value limits over the route's cancellation handle.
    let bounds = Bounds::new(claim.limits, ctx.bounds().cancel().clone());
    let range = &claim.result_range;
    let outcome = match &claim.operation {
        ScalarOperation::Add { left, right } => evaluate_integer_arithmetic(
            IntegerArithmetic::Add(&left.exact(), &right.exact()),
            Some(range),
            &bounds,
            ctx.builder(),
        ),
        ScalarOperation::Subtract { left, right } => evaluate_integer_arithmetic(
            IntegerArithmetic::Subtract(&left.exact(), &right.exact()),
            Some(range),
            &bounds,
            ctx.builder(),
        ),
        ScalarOperation::Multiply { left, right } => evaluate_integer_arithmetic(
            IntegerArithmetic::Multiply(&left.exact(), &right.exact()),
            Some(range),
            &bounds,
            ctx.builder(),
        ),
        ScalarOperation::Negate { operand } => evaluate_integer_arithmetic(
            IntegerArithmetic::Negate(&operand.exact()),
            Some(range),
            &bounds,
            ctx.builder(),
        ),
        ScalarOperation::Divide {
            left,
            right,
            profile,
        }
        | ScalarOperation::Remainder {
            left,
            right,
            profile,
        } => {
            let member = if matches!(&claim.operation, ScalarOperation::Divide { .. }) {
                DivisionMember::Quotient
            } else {
                DivisionMember::Remainder
            };
            let range = range
                .checked_copy(ctx.bounds(), ctx.builder())
                .map_err(|stop| super::stop_refusal(ctx, stop))?;
            divide(
                *profile,
                member,
                &left.exact(),
                &right.exact(),
                &IntegerDomain::Bounded(range),
                &bounds,
                ctx.builder(),
            )
        }
        ScalarOperation::Modulo { left, right } => {
            let range = range
                .checked_copy(ctx.bounds(), ctx.builder())
                .map_err(|stop| super::stop_refusal(ctx, stop))?;
            modulo(
                &left.exact(),
                &right.exact(),
                &IntegerDomain::Bounded(range),
                &bounds,
                ctx.builder(),
            )
        }
    };
    if claim.operation.is_division_family() {
        let valid = match &outcome {
            Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
                Refusal::DivisionOutOfDomain { domain, member },
            ))) => {
                domain.as_ref() == range && claim.operation.division_refusal_matches(Some(*member))
            }
            Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
                Refusal::ModuloOutOfDomain { domain },
            ))) => domain.as_ref() == range && claim.operation.division_refusal_matches(None),
            Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
                Refusal::IntegerOutOfDomain { .. },
            ))) => false,
            _ => true,
        };
        if !valid {
            return Err(ReplayRefusal::Fault(InternalFault::new(
                "replay",
                "exact-division-refusal-matches-operator-and-domain",
            )));
        }
    }
    let exact = match evaluated(as_value(outcome)).map_err(ReplayRefusal::Fault)? {
        Evaluated::Outcome(exact) => exact,
        Evaluated::Stopped(stop) => {
            return match ctx.portable_stop(stop, None) {
                Ok(record) => Ok(OperatorParityResult::Incomplete(record)),
                Err(not_a_stop) => Err(ReplayRefusal::ValueMaterialization(not_a_stop.0)),
            }
        }
    };
    // The agreement retains its own copy of the claim; the report keeps the
    // original.
    let copied = copy_identity(claim, ctx.bounds(), ctx.builder())
        .map_err(|stop| super::stop_refusal(ctx, stop))?;
    let wire = fsl_foundation::identity_text::WireLimits {
        bounds: ctx.bounds(),
        storage: ctx.builder(),
    };
    Ok(
        match scalar_agreement(ScalarClaim::Operator(Box::new(copied)), exact, &wire)
            .map_err(|stop| super::stop_refusal(ctx, stop))?
        {
            Ok(agreement) => OperatorParityResult::Agrees { agreement },
            Err(exact) => OperatorParityResult::Diverged { exact, generated },
        },
    )
}

/// A copy of `claim` under the caller's bounds, for the agreement that
/// retains its own.
fn copy_identity(
    claim: &OperatorIdentity,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<OperatorIdentity, Stop> {
    Ok(OperatorIdentity {
        obligation: claim.obligation.clone(),
        node: claim.node.clone(),
        operation: claim.operation.checked_copy(bounds, storage)?,
        occurrence: claim.occurrence.clone(),
        obligation_kind: claim.obligation_kind.clone(),
        result_range: claim.result_range.checked_copy(bounds, storage)?,
        limits: claim.limits,
        generated: claim.generated.checked_copy(bounds, storage)?,
    })
}

/// A kernel integer outcome as a kernel value outcome.
fn as_value(outcome: Outcome<Integer>) -> Outcome<Value> {
    match outcome {
        Outcome::Completed(integer) => Outcome::Completed(Value::Integer(integer)),
        Outcome::Stopped(stop) => Outcome::Stopped(stop),
    }
}

/// FR-357: replay an operator-level claim.
///
/// `wire` is the original proving context: its package name, package
/// reference, dependencies and byte provision are the call site's, its
/// `function` replay target names the enclosing function (an undeclared name
/// refuses [`ReplayRefusal::UnknownFunction`], and the scalar node must lie in
/// that function's body), its
/// `obligation_identity` is the obligation CG minted, and its `source` is
/// not read. `claim` carries the scalar node, the operator and operands, the
/// result range, the limits and the generated outcome. The returned report
/// carries the full claim identity unchanged on every outcome, a refusal of
/// the context included ([`OperatorParityReport::claim`]).
/// `obligation_identity` is recomputed
/// from the claim's ADR-013 O-09 preimage and a mismatch refuses
/// [`ReplayRefusal::ScalarIdentity`]. `replay_limits` is `replay.input_bytes`,
/// as [`crate::execute::replay`](fn@crate::execute::replay) takes it.
///
/// The entry is its route's root: the request's value limits over the
/// caller's `cancel` handle bound every stage, with the published storage
/// defaults; the exact evaluation runs under the claim's value limits over
/// the same handle.
pub fn replay_operator_parity(
    wire: ReplayRequestWire,
    packages: &ModelPackageInput,
    claim: OperatorClaim,
    replay_limits: ReplayLimits,
    cancel: &Cancel,
) -> OperatorParityReport {
    // The report carries the claim itself as its identity: moved, not copied.
    let OperatorClaim {
        node,
        operation,
        occurrence,
        obligation_kind,
        result_range,
        limits,
        generated,
    } = claim;
    let identity = OperatorIdentity {
        obligation: wire.obligation_identity.clone(),
        node,
        operation,
        occurrence,
        obligation_kind,
        result_range,
        limits,
        generated,
    };
    let request = match fsl_replay_certificate_check::request::decoder::decode(wire, replay_limits)
    {
        Ok(request) => request,
        Err(refusal) => {
            return OperatorParityReport::new(
                identity,
                OperatorParityResult::Refused(Box::new(refusal.into())),
            );
        }
    };
    let bounds = fsl_replay_spine::route::route_bounds(request.value_limits(), cancel);
    let ctx = fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let result = match settle(&request, packages, &identity, replay_limits, &ctx) {
        Ok(result) => result,
        Err(refusal) => OperatorParityResult::Refused(Box::new(refusal)),
    };
    OperatorParityReport::new(identity, result)
}

/// The identity ADR-013 O-09's preimage gives `claim`, which must be the
/// request's `claimed` one. A preimage the encoder refuses gives no identity,
/// so it refuses whatever `claimed` is.
pub(super) fn verify_obligation(
    claim: &OperatorIdentity,
    claimed: ObligationIdentity,
    ctx: &EvalContext<'_>,
) -> Result<(), ReplayRefusal> {
    let mismatch = |cause| ReplayRefusal::ScalarIdentity(Box::new(cause));
    let preimage = preimage_of(claim, ctx.bounds(), ctx.builder())
        .map_err(|stop| super::stop_refusal(ctx, stop))?;
    let recomputed = parity_obligation(&preimage)
        .map_err(|error| mismatch(ScalarIdentityMismatch::Encoding(error)))?;
    if recomputed == claimed {
        Ok(())
    } else {
        Err(mismatch(ScalarIdentityMismatch::Obligation {
            claimed,
            recomputed,
        }))
    }
}

/// The O-09 preimage of an operator claim: one range-domain argument per
/// operand, each range copied under the caller's bounds.
pub(super) fn preimage_of(
    claim: &OperatorIdentity,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<ParityPreimage, Stop> {
    let (first, second) = claim.operation.operands();
    Ok(ParityPreimage {
        node: claim.node.clone(),
        occurrence: claim.occurrence.clone(),
        obligation_kind: claim.obligation_kind.clone(),
        arguments: std::iter::once(first)
            .chain(second)
            .map(|operand| {
                Ok(ParityArgument {
                    identity: operand.identity.clone(),
                    domain: Domain::Range(operand.range.checked_copy(bounds, storage)?),
                })
            })
            .collect::<Result<_, Stop>>()?,
    })
}

#[implements("FR-357-AC-11")]
fn settle(
    request: &ReplayRequest,
    packages: &ModelPackageInput,
    claim: &OperatorIdentity,
    replay_limits: ReplayLimits,
    ctx: &EvalContext<'_>,
) -> Result<OperatorParityResult, ReplayRefusal> {
    ctx.poll().map_err(ReplayRefusal::Stopped)?;
    let function_name = function_target(request, ReplayEntry::ReplayOperatorParity)?;
    let limits = request_limits(
        request.stage_limits(),
        request.value_limits(),
        replay_limits,
    )?;
    let published = super::preparation_bounds(ctx);
    let preparation = super::preparation_ctx(&published, ctx);
    crate::execute::admit_function_source_observation(
        request,
        limits.observation,
        &preparation,
        preparation.builder(),
    )?;
    let compiled = recompile_under_published_limits::<fsl_package::UseEmissionBudget>(
        request,
        packages,
        &limits,
        ctx.route(),
    )?;
    let package = compiled.package.clone();
    let checked_graph = compiled.checked.package().checker_record();
    let graph = checked_graph.semantic_graph();
    let operator = claim.operation.operator();
    let node = graph.node(claim.node.clone()).ok_or_else(|| {
        ReplayRefusal::ScalarIdentity(Box::new(ScalarIdentityMismatch::Node {
            node: claim.node.clone(),
            package: package.clone(),
        }))
    })?;
    if !applies(node, operator) {
        return Err(ReplayRefusal::ScalarIdentity(Box::new(
            ScalarIdentityMismatch::Operator {
                node: claim.node.clone(),
                operator,
                package: package.clone(),
            },
        )));
    }
    let (_, function) = lookup(compiled.own(), function_name)?;
    if !in_body(graph, function.identity(), node.key()) {
        return Err(ReplayRefusal::ScalarIdentity(Box::new(
            ScalarIdentityMismatch::Function {
                node: claim.node.clone(),
                function: function_name.clone(),
                package: package.clone(),
            },
        )));
    }
    if checked_graph
        .checked()
        .occurrences()
        .resolve(&node.key().clone(), &claim.occurrence)
        .is_none()
    {
        return Err(ReplayRefusal::ScalarIdentity(Box::new(
            ScalarIdentityMismatch::Occurrence {
                node: claim.node.clone(),
                occurrence: claim.occurrence.clone(),
            },
        )));
    }
    check_node_operands(node, &claim.node, &claim.operation, &preparation)?;
    verify_obligation(claim, request.obligation_identity(), &preparation)?;
    compare(claim, ctx)
}
