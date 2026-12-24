// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-357: [`replay_value_parity`], the replay facade's entry for a
//! function-level value-parity claim about a non-`Boolean` function `f`.
//!
//! The claim says the generated code agrees with FSL's semantics: at
//! `f`'s declared parameter bindings `b`, the generated outcome equals FSL's
//! exact `f(b)`. It is a claim about the lowering, not about the spec.
//! The replay recompiles the package by FR-098's rules, admits `b` against
//! `f`'s declared signature (S6a), evaluates `f(b)` with the exact
//! evaluator and compares FSL's outcome to the generated one. It never
//! settles a `Refuted` result: that stays with a `Boolean` predicate that is
//! false at the bindings ([`super::replay`]).

use filament_eval::FamilyOutcome;
use filament_exact::{Bounds, Cancel, Stop, StorageBudget};
use filament_semantic_value::call::InputRefusal;
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::supplied_stop::{SuppliedFailure, SuppliedRun, SuppliedStop};
use fsl_eval::context::EvalContext;
use fsl_eval::value::{input_refusal_code, CheckedPackageEvaluation};
use fsl_foundation::stop_record::StopRecord;
use fsl_package::CheckedPackage;
use fsl_replay_base::proof_result::scalar_agreement::ScalarAgreement;
use fsl_replay_base::result::terminal_data::IncompleteCause;
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::object_environment::ObjectEnvironment;

use super::argument::{self, Stopped};
use super::{
    arguments, call_failure_to_replay_refusal, function_target, preparation_bounds,
    preparation_ctx, recompile_under_published_limits, request_limits, select, Claim,
    ReplayRefusal, ScalarIdentityMismatch, Selected,
};
use crate::scalar::{
    evaluated, scalar_agreement, Evaluated, ScalarClaim, ScalarOutcome, ValueClaim, ValueIdentity,
};
use fsl_foundation::QualifiedName;
use fsl_replay_base::bounds::ReplayLimits;
use fsl_replay_base::proof_result::{InconclusiveCause, TerminalValue};
use fsl_replay_base::target::ReplayEntry;
use fsl_replay_certificate_check::request::decoder::ReplayRequestWire;
use fsl_replay_certificate_check::request::ReplayRequest;
use fsl_replay_spine::spine::call_site::value_identity::{
    declaration_occurrence, value_parity_obligation, value_parity_preimage,
};

/// FR-357: what a value-parity replay found. None of these is a `Refuted`
/// result.
#[derive(Debug)]
pub enum ValueParityResult {
    /// FSL's outcome differs from the generated one: the generated code
    /// does not implement FSL's semantics, a lowering defect and a generator
    /// fault (`TerminalValue::Failed`).
    Diverged {
        /// FSL's outcome at the bindings.
        fsl: ScalarOutcome,
        /// The generated outcome the witness carried.
        generated: ScalarOutcome,
    },
    /// FSL's outcome equals the generated one: the counterexample does not
    /// reproduce, which is `inconclusive` with
    /// `InconclusiveCause::ScalarAgrees`, a harness defect.
    Agrees {
        /// The claim and the outcome both sides reached.
        agreement: ScalarAgreement,
    },
    /// The bindings fail S6a admission against the function's declared
    /// signature (a value of the wrong kind, or outside a parameter's
    /// declared domain). Inputs are refused; no outcome is compared.
    RefusedInput(InputRefusal),
    /// The evaluation stopped at a value limit or cancellation before it
    /// produced an outcome, so there is nothing to compare.
    Incomplete(Box<StopRecord>),
    /// A pre-call limit of the request stopped the arguments' conversion or
    /// admission before the call (FR-277), so there is nothing to compare.
    PreCallIncomplete(Box<SuppliedStop>),
    /// The request failed before any outcome: FR-098's refusals (a stale
    /// package, an unknown function, an unbound parameter, a `Boolean`
    /// function) and a broken checked invariant.
    Refused(Box<ReplayRefusal>),
}

/// What a value-parity replay settled, with the full claim identity carried
/// through unchanged on every outcome, a refusal included.
#[derive(Debug)]
pub struct ValueParityReport {
    claim: ValueIdentity,
    result: ValueParityResult,
}

impl ValueParityReport {
    /// The claim identity the request and the generated outcome fixed. A
    /// consumer checks `claim()` equals the claim it sent.
    pub fn claim(&self) -> &ValueIdentity {
        &self.claim
    }

    /// What the replay found.
    pub fn result(&self) -> &ValueParityResult {
        &self.result
    }

    /// The terminal value this report settles ([`ValueParityResult::into_terminal_value`]).
    pub fn into_terminal_value(self) -> TerminalValue {
        self.result.into_terminal_value()
    }
}

impl ValueParityResult {
    /// The terminal value this result settles: `Failed` for a divergence,
    /// `Inconclusive(ScalarAgrees)` for an agreement,
    /// `Inconclusive(ReplayRefused)` with the admission refusal's code for a
    /// refused input, `Incomplete` for a reached limit and the request
    /// refusal's own settlement for a refusal.
    pub fn into_terminal_value(self) -> TerminalValue {
        match self {
            Self::Diverged { .. } => TerminalValue::Failed,
            Self::Agrees { agreement, .. } => {
                TerminalValue::Inconclusive(InconclusiveCause::ScalarAgrees(agreement))
            }
            Self::RefusedInput(refusal) => TerminalValue::Inconclusive(
                InconclusiveCause::ReplayRefused(input_refusal_code(&refusal)),
            ),
            Self::Incomplete(_) | Self::PreCallIncomplete(_) => {
                TerminalValue::Incomplete(IncompleteCause::ResourceExhausted)
            }
            Self::Refused(refusal) => TerminalValue::from(&*refusal),
        }
    }
}

/// FR-357: replay a function-level value-parity claim.
///
/// `wire` names the proved package, the non-`Boolean` function `f` and the
/// bindings of `f`'s declared parameters, and nothing else, in its `source`
/// (FR-098's request, whose `source` is the witness's bindings).
/// `value_claim` is the driver's observation: the generated outcome at those
/// bindings (FR-484).
/// After the target, recompile, package, `UnknownFunction` and
/// `NotAValueFunction` checks and before the argument join, the request's
/// occurrence key must be `f`'s `declaration` occurrence
/// ([`ReplayRefusal::ClaimOccurrence`]) and its obligation identity the one
/// FR-484's preimage gives ([`ReplayRefusal::ScalarIdentity`]). A binding that names no
/// parameter of `f`, a parameter bound twice or not at all, and every other
/// failure before an outcome refuses as FR-098's does
/// ([`ValueParityResult::Refused`]); a function whose declared result is
/// `Boolean` refuses [`ReplayRefusal::NotAValueFunction`]. The report carries
/// the full claim identity on every outcome ([`ValueParityReport::claim`]).
/// `replay_limits` is `replay.input_bytes`, as [`crate::execute::replay`](fn@crate::execute::replay) takes it.
///
/// The entry is its route's root: the request's value limits over the
/// caller's `cancel` handle bound every stage, the call included, with the
/// published storage defaults.
pub fn replay_value_parity(
    wire: ReplayRequestWire,
    packages: &ModelPackageInput,
    value_claim: ValueClaim,
    replay_limits: ReplayLimits,
    cancel: &Cancel,
) -> ValueParityReport {
    let claim = ValueIdentity::sent(&wire, value_claim);
    let settled = fsl_replay_certificate_check::request::decoder::decode(wire, replay_limits)
        .map_err(ReplayRefusal::from)
        .and_then(|request| {
            let bounds = fsl_replay_spine::route::route_bounds(request.value_limits(), cancel);
            let mut ctx = fsl_replay_spine::route::route_ctx(
                &bounds,
                filament_eval::StorageLimits::default(),
            );
            settle(request, packages, &claim, replay_limits, &mut ctx)
        });
    let result = match settled {
        Ok(result) => result,
        Err(refusal) => match refusal.input_refusal() {
            Some(input) => ValueParityResult::RefusedInput(input.clone()),
            None => ValueParityResult::Refused(Box::new(refusal)),
        },
    };
    ValueParityReport { claim, result }
}

/// A supplied-value phase stopped before the call: a ceiling is the report's
/// pre-call incomplete, any other stop its own typed refusal.
fn pre_call(failure: SuppliedFailure) -> Result<ValueParityResult, ReplayRefusal> {
    match failure {
        SuppliedFailure::Stop(stop) if stop.limit().is_some() => {
            Ok(ValueParityResult::PreCallIncomplete(stop))
        }
        SuppliedFailure::Stop(stop) => Err(ReplayRefusal::Supplied(stop)),
        SuppliedFailure::Unsupported(stop) => Err(ReplayRefusal::UnsupportedHelper(stop)),
        SuppliedFailure::Fault(fault) => Err(ReplayRefusal::Fault(fault)),
    }
}

/// FR-484: the request's occurrence key is the selected function's one
/// `declaration` occurrence, then the request's obligation identity is the
/// one the recompiled package's preimage gives. The preimage is built from
/// the package alone; the request carries the identity and nothing else of it.
fn check_identity(
    request: &ReplayRequest,
    package: &CheckedPackage,
    call: &Selected,
    function: &QualifiedName,
    ctx: &EvalContext<'_>,
) -> Result<(), ReplayRefusal> {
    let replay_target = request
        .replay_target()
        .ok_or(ReplayRefusal::WrongModelGraphEntry)?;
    let key = replay_target.occurrence_key().ok_or_else(|| {
        ReplayRefusal::Fault(InternalFault::new(
            "replay",
            "function-request-carries-an-occurrence-key",
        ))
    })?;
    let declared = declaration_occurrence(call.identity.clone(), ctx.bounds(), ctx.builder())
        .map_err(|stop| super::stop_refusal(ctx, stop))?;
    if *key != declared {
        return Err(ReplayRefusal::ClaimOccurrence {
            key: key.clone(),
            function: function.clone(),
        });
    }
    let mismatch = |cause| ReplayRefusal::ScalarIdentity(Box::new(cause));
    let preimage = value_parity_preimage(package, call.identity.clone(), &call.parameters)
        .map_err(ReplayRefusal::Fault)?;
    let recomputed = value_parity_obligation(&preimage)
        .map_err(|error| mismatch(ScalarIdentityMismatch::Encoding(error)))?;
    let claimed = request.obligation_identity();
    if claimed == recomputed {
        Ok(())
    } else {
        Err(mismatch(ScalarIdentityMismatch::Obligation {
            claimed,
            recomputed,
        }))
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
fn settle(
    request: ReplayRequest,
    packages: &ModelPackageInput,
    claim: &ValueIdentity,
    replay_limits: ReplayLimits,
    ctx: &mut EvalContext<'_>,
) -> Result<ValueParityResult, ReplayRefusal> {
    ctx.poll().map_err(ReplayRefusal::Stopped)?;
    let function = function_target(&request, ReplayEntry::ReplayValueParity)?;
    // FR-484: a value-parity claim has no proving run, so it carries no
    // profile selection; lock rows are never read here.
    if !request.profile_selections().is_empty() {
        return Err(ReplayRefusal::UnusedProfileSelections {
            selections: request.profile_selections().to_vec(),
        });
    }
    let limits = request_limits(
        request.stage_limits(),
        request.value_limits(),
        replay_limits,
    )?;
    let published = preparation_bounds(ctx);
    let preparation = preparation_ctx(&published);
    crate::execute::admit_function_source_observation(
        &request,
        limits.observation,
        &preparation,
        preparation.builder(),
    )?;
    let compiled = recompile_under_published_limits::<fsl_package::UseEmissionBudget>(
        &request,
        packages,
        &limits,
        ctx.bounds().cancel(),
    )?;
    let package = compiled.checked.package();
    let call = select(compiled.own(), function, Claim::ValueParity, &preparation)?;
    check_identity(&request, package, &call, function, &preparation)?;
    let joined = arguments(
        &call,
        request.source(),
        request.obligation_identity(),
        None,
        &preparation,
    )?;
    let mut run = SuppliedRun::new(
        request.supplied_limits(),
        ctx.bounds().clone(),
        ctx.builder().clone(),
    )
    .map_err(ReplayRefusal::Supplied)?;
    let converted = match argument::convert_arguments(
        package,
        &call.types,
        &joined,
        &mut run,
        &super::argument::reference_model(&compiled, package),
    ) {
        Ok(converted) => converted,
        Err(Stopped::Refusal(refusal)) => return Err(*refusal),
        Err(Stopped::Supplied(failure)) => return pre_call(failure),
        Err(Stopped::Kernel(stop)) => return Err(ReplayRefusal::Stopped(Box::new(stop))),
    };
    let evaluation = match package.call_supplied(
        &call.name,
        converted.values,
        &ObjectEnvironment::default(),
        ctx,
        &mut run,
    ) {
        Ok(evaluation) => evaluation,
        Err(failure) => {
            return match run.failure() {
                Some(recorded) => pre_call(recorded.clone()),
                None => Err(call_failure_to_replay_refusal(failure, ctx)),
            };
        }
    };
    ctx.poll().map_err(ReplayRefusal::Stopped)?;
    let at = evaluation.stop;
    let outcome = match evaluation.outcome {
        FamilyOutcome::Evaluated(outcome) => outcome,
        // A function's call is a kernel evaluation; a family-owned result
        // is not one.
        FamilyOutcome::FamilyEvaluated(_) => {
            return Err(ReplayRefusal::Fault(InternalFault::new(
                "replay",
                "function-call-completes-a-kernel-outcome",
            )));
        }
        // See `replay`: the probe variant has no arm of its own.
        #[cfg(seam_probe_replay_downstream)]
        FamilyOutcome::__SeamProbe => {
            unreachable!("never constructed outside the probe build")
        }
    };
    let fsl = match evaluated(outcome).map_err(ReplayRefusal::Fault)? {
        Evaluated::Outcome(fsl) => fsl,
        Evaluated::Stopped(stop) => {
            return match ctx.portable_stop(stop, at.as_deref()) {
                Ok(record) => Ok(ValueParityResult::Incomplete(record)),
                Err(not_a_stop) => Err(ReplayRefusal::ValueMaterialization(not_a_stop.0)),
            }
        }
    };
    let wire = fsl_foundation::identity_text::WireLimits {
        bounds: ctx.bounds(),
        storage: ctx.builder(),
    };
    let stopped = |stop| super::stop_refusal(ctx, stop);
    // The agreement retains its own copy of the claim; the report keeps the
    // original.
    let copied = copy_identity(claim, ctx.bounds(), ctx.builder()).map_err(stopped)?;
    Ok(
        match scalar_agreement(ScalarClaim::Function(Box::new(copied)), fsl, &wire)
            .map_err(stopped)?
        {
            Ok(agreement) => ValueParityResult::Agrees { agreement },
            Err(fsl) => ValueParityResult::Diverged {
                fsl,
                generated: copy_outcome(&claim.generated, ctx.bounds(), ctx.builder())
                    .map_err(stopped)?,
            },
        },
    )
}

/// A copy of `claim` under the caller's bounds, for the agreement that
/// retains its own. The shared source is the claim's own handle.
fn copy_identity(
    claim: &ValueIdentity,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<ValueIdentity, Stop> {
    Ok(ValueIdentity {
        obligation: claim.obligation.clone(),
        package: claim.package.clone(),
        function: claim.function.clone(),
        occurrence_key: claim.occurrence_key.clone(),
        source: std::sync::Arc::clone(&claim.source),
        limits: claim.limits,
        supplied: claim.supplied,
        generated: copy_outcome(&claim.generated, bounds, storage)?,
    })
}

/// A copy of a generated `outcome` under the caller's bounds.
fn copy_outcome(
    outcome: &ScalarOutcome,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<ScalarOutcome, Stop> {
    Ok(match outcome {
        ScalarOutcome::Value(value) => {
            ScalarOutcome::Value(Box::new(value.checked_copy(bounds, storage)?))
        }
        ScalarOutcome::OutOfRange => ScalarOutcome::OutOfRange,
        ScalarOutcome::Undefined => ScalarOutcome::Undefined,
        ScalarOutcome::OtherRefusal => ScalarOutcome::OtherRefusal,
        ScalarOutcome::Equality(equality) => ScalarOutcome::Equality(*equality),
    })
}
