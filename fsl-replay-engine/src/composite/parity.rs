// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-358: [`replay_composite_parity`] and [`settle_verified_shadow`], the
//! replay facade's two entries for a composite `bounded_shadow`
//! equality-parity claim.
//!
//! Both recompile the request's package, select the claimed node, derive its
//! operands' positions and bounds, and tie the obligation identity before
//! anything settles ([`prepare`]). The falsified entry then evaluates the
//! language's exact equality on the operands CG decoded and compares it with
//! the retained shadow result; the verified entry reads no native
//! observation and tells `Proved` from `Tested` by what the harness covered.
//! Neither selects a `Boolean` function or calls [`super::replay`], and no
//! row settles `Refuted`.

use filament_exact::NodeKey;
use std::collections::BTreeMap;

use filament_exact::{planned_equality, Bounds, Outcome, Stop, Value, ValueLimits};
use filament_exact::{Cancel, IntegerInterval};
use filament_semantic_value::bound::DomainKey;
use filament_semantic_value::declaration::EqualityOperator;
use filament_semantic_value::supplied_stop::{
    SuppliedCause, SuppliedFailure, SuppliedPhase, SuppliedRun, SuppliedStop,
};
use fsl_eval::context::EvalContext;
use fsl_semantics::model::intake::ModelPackageInput;

use super::{
    CompositeParityReport, CompositeParityResult, IncompleteStage, VerifiedShadowReport,
    VerifiedShadowResult,
};
use crate::execute::argument::{self, Stopped};
use crate::execute::composite_domain::derive;
use crate::execute::composite_site::{locate, Operand, Site};
use crate::execute::parity_identity::{
    parity_obligation, BoundEntries, Domain, ParityArgument, ParityIdentityError, ParityPreimage,
};
use crate::execute::refusal::fault;
use crate::execute::scalar_site::operand_identities;
use crate::execute::ScalarIdentityMismatch;
use crate::execute::{
    function_target, recompile_under_published_limits, request_limits, Recompiled, ReplayRefusal,
};
use crate::scalar::{
    scalar_agreement, CompositeEvidence, CompositeIdentity, CompositeParityClaim, EqualityOutcome,
    FalsifiedParity, NativeParityObservation, OperandIdentity, OperandRefusal, Refinement,
    ScalarClaim, ScalarOutcome, VerifiedShadow,
};
use fsl_replay_base::bounds::ReplayLimits;
use fsl_replay_base::target::ReplayEntry;
use fsl_replay_base::witness::WitnessValue;
use fsl_replay_certificate_check::request::decoder::ReplayRequestWire;
use fsl_replay_certificate_check::request::ReplayRequest;

/// What the common steps (FR-358 steps 1 to 6) settled about a request and
/// its claim.
struct Prepared {
    request: ReplayRequest,
    compiled: Recompiled,
    operands: [Operand; 2],
    /// Whether every derived position is covered by the harness bounds.
    covered: bool,
}

/// The decoded request of `wire`, and the route bounds its value limits make
/// over the caller's `cancel` handle: each entry is the root of its route.
fn route(
    wire: ReplayRequestWire,
    replay_limits: ReplayLimits,
    cancel: &Cancel,
) -> Result<(ReplayRequest, Bounds), ReplayRefusal> {
    let request = fsl_replay_certificate_check::request::decoder::decode(wire, replay_limits)?;
    let bounds = fsl_replay_spine::route::route_bounds(request.value_limits(), cancel);
    Ok((request, bounds))
}

/// FR-358's common steps, in order, stopping at the first refusal.
fn prepare(
    request: ReplayRequest,
    packages: &ModelPackageInput,
    claim: &CompositeParityClaim,
    replay_limits: ReplayLimits,
    ctx: &mut EvalContext<'_>,
) -> Result<Prepared, ReplayRefusal> {
    ctx.poll().map_err(ReplayRefusal::Stopped)?;
    let function = function_target(&request, ReplayEntry::ReplayCompositeParity)?;
    let limits = request_limits(
        request.stage_limits(),
        request.value_limits(),
        replay_limits,
    )?;
    let published = crate::execute::preparation_bounds(ctx);
    let mut preparation = crate::execute::preparation_ctx(&published);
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
    let site = locate(
        &compiled,
        function,
        &claim.node,
        &claim.occurrence,
        claim.operator,
        &mut preparation,
    )?;
    let package = compiled.checked.package();
    let parameters = distinct_parameters(&site);
    let limit = limits.spine.checking.nodes();
    let mut positions = derive(&parameters, package, limit, &preparation)?;
    positions.declare(request.declared_domains())?;
    let harness = positions.harness(&claim.harness_bounds)?;
    identity_tie(&request, &compiled, &site, claim, &preparation)?;
    let covered = positions.covered(&harness);
    Ok(Prepared {
        request,
        compiled,
        operands: site.operands,
        covered,
    })
}

/// The distinct parameter operands of the claimed node, ascending by node id,
/// each with its declared type.
fn distinct_parameters(site: &Site) -> Vec<(NodeKey, &filament_exact::ValueType)> {
    let mut parameters: BTreeMap<NodeKey, &filament_exact::ValueType> = BTreeMap::new();
    for operand in &site.operands {
        if let Operand::Parameter { node, value_type } = operand {
            parameters.insert(node.clone(), value_type);
        }
    }
    parameters.into_iter().collect()
}

/// FR-358 step 6, the one call site of the identity tie. The claimed node's
/// operands are checked against the recompiled package position by position
/// (a parameter operand must be the node's child at its position), then
/// ADR-013 O-09's one parity preimage is built (operator application at the
/// node, one argument per operand: a parameter's domain is its harness bounds,
/// a literal's has no free position) and recomputed through [`parity_obligation`];
/// an identity that differs from the request's, or a preimage the encoder
/// refuses, refuses `ScalarIdentity` and never yields an identity.
pub(crate) fn identity_tie(
    request: &ReplayRequest,
    compiled: &Recompiled,
    site: &Site,
    claim: &CompositeParityClaim,
    ctx: &EvalContext<'_>,
) -> Result<(), ReplayRefusal> {
    let mismatch = |cause: ScalarIdentityMismatch| ReplayRefusal::ScalarIdentity(Box::new(cause));
    let preimage = parity_preimage(compiled, site, claim, ctx)?;
    let recomputed = parity_obligation(&preimage)
        .map_err(|error| mismatch(ScalarIdentityMismatch::Encoding(error)))?;
    if recomputed == request.obligation_identity() {
        Ok(())
    } else {
        Err(mismatch(ScalarIdentityMismatch::Obligation {
            claimed: request.obligation_identity(),
            recomputed,
        }))
    }
}

/// The O-09 parity preimage of `claim` at `site`, after the membership
/// checks against the recompiled package.
pub(crate) fn parity_preimage(
    compiled: &Recompiled,
    site: &Site,
    claim: &CompositeParityClaim,
    ctx: &EvalContext<'_>,
) -> Result<ParityPreimage, ReplayRefusal> {
    let mismatch = |cause: ScalarIdentityMismatch| ReplayRefusal::ScalarIdentity(Box::new(cause));
    let stopped = |stop| crate::execute::stop_refusal(ctx, stop);
    let encoding = |error| match error {
        ParityIdentityError::Encode(error) => mismatch(ScalarIdentityMismatch::Encoding(error)),
        ParityIdentityError::Stopped(stop) => stopped(stop),
    };
    let graph = compiled.checked.package().checker_record().semantic_graph();
    let node = graph
        .node(claim.node.clone())
        .ok_or_else(|| fault("claimed-node-is-in-the-graph"))?;
    let identities = operand_identities(node, &claim.node).map_err(mismatch)?;
    let mut arguments = Vec::with_capacity(2);
    for (position, (operand, identity)) in site.operands.iter().zip(identities).enumerate() {
        let domain = match (operand, identity.clone()) {
            (
                Operand::Parameter {
                    node: parameter, ..
                },
                OperandIdentity::GraphChild(found),
            ) => {
                if found != *parameter {
                    return Err(mismatch(ScalarIdentityMismatch::OperandChild {
                        node: claim.node.clone(),
                        position,
                        claimed: Box::new(parameter.clone()),
                        found: Some(Box::new(found)),
                    }));
                }
                let bounds = claim
                    .harness_bounds
                    .iter()
                    .filter(|bound| match bound.domain() {
                        DomainKey::Node { node, .. } => node == parameter,
                        DomainKey::Population { .. } => false,
                    })
                    .map(|bound| bound.checked_copy(ctx.bounds(), ctx.builder()))
                    .collect::<Result<Vec<_>, _>>()
                    .map_err(stopped)?;
                Domain::Bounds(
                    BoundEntries::new(bounds, ctx.bounds(), ctx.builder()).map_err(encoding)?,
                )
            }
            (
                Operand::Parameter {
                    node: parameter, ..
                },
                OperandIdentity::InlineLiteral,
            ) => {
                return Err(mismatch(ScalarIdentityMismatch::OperandChild {
                    node: claim.node.clone(),
                    position,
                    claimed: Box::new(parameter.clone()),
                    found: None,
                }))
            }
            (Operand::Literal { value, .. }, OperandIdentity::InlineLiteral) => {
                let Value::Integer(value) = value else {
                    return Err(mismatch(ScalarIdentityMismatch::NotInlineLiteral {
                        node: claim.node.clone(),
                        position,
                    }));
                };
                let (bounds, storage) = (ctx.bounds(), ctx.builder());
                let point = value
                    .checked_copy(bounds, storage)
                    .and_then(|lower| Ok((lower, value.checked_copy(bounds, storage)?)))
                    .and_then(|(lower, upper)| {
                        IntegerInterval::construct(lower, upper, bounds, storage)
                    })
                    .map_err(stopped)?;
                Domain::Range(point)
            }
            // A composite literal is a graph node of its own: it ranges over
            // exactly its value, so it names no free position.
            (Operand::Literal { .. }, OperandIdentity::GraphChild(_)) => Domain::Bounds(
                BoundEntries::new(Vec::new(), ctx.bounds(), ctx.builder()).map_err(encoding)?,
            ),
        };
        arguments.push(ParityArgument { identity, domain });
    }
    Ok(ParityPreimage {
        node: claim.node.clone(),
        occurrence: site.occurrence.origin().clone(),
        obligation_kind: claim.obligation_kind.clone(),
        arguments,
    })
}

/// FR-358: replay a falsified composite `bounded_shadow` item.
///
/// `wire` is the original proving context: its package name, package
/// reference, dependencies and byte provision, the enclosing function of the
/// claimed node as the `function` replay target, the `obligation_identity` CG minted
/// and the proving run's declared domains; its `source` is not read. `claim`
/// names the equality node and the harness bounds, and `falsified` carries
/// the operands CG decoded from the falsifying draw with the retained shadow
/// comparison, the driver's native observation and the refinement evidence.
///
/// `replay_limits` is `replay.input_bytes`, as [`crate::execute::replay`](fn@crate::execute::replay) takes it.
/// The common steps refuse first, with the full claim carried
/// ([`CompositeParityReport::claim`]). Then the first matching row settles:
/// F-1 a refinement disagreement, F-2 a native stop, F-3 an operand failing
/// admission, F-4 an accounting limit hit while admitting, F-5 FSL's own
/// exact-evaluation limit, F-6 a refinement ceiling and F-7 the comparison.
///
/// The entry is its route's root: the request's value limits over the
/// caller's `cancel` handle bound every stage, with the published storage
/// defaults.
pub fn replay_composite_parity(
    wire: ReplayRequestWire,
    packages: &ModelPackageInput,
    claim: CompositeParityClaim,
    falsified: FalsifiedParity,
    replay_limits: ReplayLimits,
    cancel: &Cancel,
) -> Result<CompositeParityReport, ReplayRefusal> {
    // The identity is built before anything is decoded, over the caller's
    // handle; a stop is carried.
    let identity_bounds = identity_bounds(cancel);
    let identity_ctx = fsl_replay_spine::route::route_ctx(
        &identity_bounds,
        filament_eval::StorageLimits::default(),
    );
    let identity = falsified_identity(
        wire.obligation_identity.clone(),
        &claim,
        &falsified,
        &identity_ctx,
    )?;
    let result = match route(wire, replay_limits, cancel).and_then(|(request, bounds)| {
        let mut ctx =
            fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
        let prepared = prepare(request, packages, &claim, replay_limits, &mut ctx)?;
        falsified_rows(&prepared, &claim, &identity, falsified, &ctx)
    }) {
        Ok(result) => result,
        Err(refusal) => CompositeParityResult::Refused(Box::new(refusal)),
    };
    Ok(CompositeParityReport::new(identity, result))
}

/// The bounds a claim's identity is built under before anything is decoded.
/// It retains what the caller already holds, so the claim's exact-evaluation
/// limits do not apply to it: every outcome carries the full claim, however
/// tight those limits are. Its storage is bounded by the route's builder
/// owner, and it observes `cancel`.
fn identity_bounds(cancel: &Cancel) -> Bounds {
    fsl_replay_spine::route::route_bounds(
        ValueLimits {
            integer_bits: u64::MAX,
            decimal_digits: u64::MAX,
            scale_expansion: u64::MAX,
            text_input_bytes: u64::MAX,
            text_scalars: u64::MAX,
            normalized_scalars: u64::MAX,
            unit_edges: u64::MAX,
            value_occurrences: u64::MAX,
        },
        cancel,
    )
}

/// The identity of a falsified `claim`, built under `ctx`; a stop of the
/// copy is carried.
fn falsified_identity(
    obligation: fsl_package_base::ObligationIdentity,
    claim: &CompositeParityClaim,
    falsified: &FalsifiedParity,
    ctx: &EvalContext<'_>,
) -> Result<CompositeIdentity, ReplayRefusal> {
    let stopped = |stop| crate::execute::stop_refusal(ctx, stop);
    let evidence = CompositeEvidence::Falsified(Box::new(
        falsified
            .checked_copy(ctx.bounds(), ctx.builder())
            .map_err(stopped)?,
    ));
    CompositeIdentity::new(obligation, claim, evidence, ctx.bounds(), ctx.builder())
        .map_err(stopped)
}

fn falsified_rows(
    prepared: &Prepared,
    claim: &CompositeParityClaim,
    identity: &CompositeIdentity,
    falsified: FalsifiedParity,
    ctx: &EvalContext<'_>,
) -> Result<CompositeParityResult, ReplayRefusal> {
    // F-1.
    if falsified.refinement == Refinement::Disagreed {
        return Ok(CompositeParityResult::Disagreed);
    }
    // F-2: before admission, so an artifact fault is never hidden.
    match &falsified.native {
        NativeParityObservation::Incomplete(_) | NativeParityObservation::ExecutionFault(_) => {
            return Ok(CompositeParityResult::GeneratedFault {
                native: falsified.native,
            })
        }
        NativeParityObservation::Completed(_) | NativeParityObservation::Refused(_) => {}
    }
    // F-3 and F-4.
    let admitted = match admit(prepared, &falsified.operands, ctx)? {
        Admission::Admitted(admitted) => admitted,
        Admission::Refused(index) => {
            return Ok(CompositeParityResult::RefusedInput(OperandRefusal {
                index,
            }))
        }
        Admission::Stopped(incomplete) => {
            return Ok(CompositeParityResult::Incomplete {
                stage: IncompleteStage::Admission(incomplete),
            })
        }
    };
    // F-5.
    let [left, right] = admitted.as_ref();
    let exact = match exact_equality(left, right, claim.operator, claim.limits, ctx)? {
        Exact::Outcome(exact) => exact,
        Exact::Stopped(stop) => {
            return Ok(CompositeParityResult::Incomplete {
                stage: IncompleteStage::ExactEvaluation(stop),
            })
        }
    };
    // F-6.
    if falsified.refinement == Refinement::CeilingReached {
        return Ok(CompositeParityResult::Incomplete {
            stage: IncompleteStage::RefinementCeiling,
        });
    }
    // F-7.
    let wire = fsl_foundation::identity_text::WireLimits {
        bounds: ctx.bounds(),
        storage: ctx.builder(),
    };
    Ok(
        match scalar_agreement(
            ScalarClaim::CompositeEquality(Box::new(falsified_identity(
                identity.obligation.clone(),
                claim,
                &falsified,
                ctx,
            )?)),
            ScalarOutcome::Equality(exact),
            &wire,
        )
        .map_err(|stop| crate::execute::stop_refusal(ctx, stop))?
        {
            Ok(agreement) => CompositeParityResult::Agrees { agreement },
            Err(_) => CompositeParityResult::Diverged {
                exact,
                shadow: falsified.shadow,
            },
        },
    )
}

/// What admitting the two operands found.
enum Admission {
    Admitted(Box<[Value; 2]>),
    /// The operand at this position failed admission.
    Refused(usize),
    /// A pre-call limit of the request stopped the admission.
    Stopped(Box<SuppliedStop>),
}

/// Admit each operand against its domain through FR-098's conversion and
/// S6a admission, under the route's bounds and storage: a parameter operand
/// against its declared type, a literal operand when it equals the
/// package's literal under the kernel's equality relation.
fn admit(
    prepared: &Prepared,
    operands: &[WitnessValue; 2],
    ctx: &EvalContext<'_>,
) -> Result<Admission, ReplayRefusal> {
    let package = prepared.compiled.checked.package();
    // One run for both operands: the helper budgets are cumulative.
    let mut run = SuppliedRun::new(
        prepared.request.supplied_limits(),
        ctx.bounds().clone(),
        ctx.builder().clone(),
    )
    .map_err(ReplayRefusal::Supplied)?;
    let mut admitted = Vec::with_capacity(2);
    for (index, (operand, witness)) in prepared.operands.iter().zip(operands).enumerate() {
        let declared = std::slice::from_ref(operand.value_type());
        let mut converted = match argument::convert_arguments(
            package,
            declared,
            std::slice::from_ref(witness),
            &mut run,
            &argument::reference_model(&prepared.compiled, package),
        ) {
            Ok(converted) => converted,
            Err(Stopped::Refusal(refusal)) => match *refusal {
                ReplayRefusal::Input(_) | ReplayRefusal::NativePayload { .. } => {
                    return Ok(Admission::Refused(index));
                }
                other => return Err(other),
            },
            Err(Stopped::Supplied(failure)) => return stopped(index, failure),
            Err(Stopped::Kernel(stop)) => return Err(ReplayRefusal::Stopped(Box::new(stop))),
        };
        let value = converted
            .values
            .pop()
            .ok_or_else(|| fault("converted-operand"))?;
        // S6a admission of the converted operand against its declared type,
        // in the admission phase of the same run (FR-358, FR-277): the
        // conversion above does not decide a root numeric domain or B.
        if let Err(failure) = run.admit(
            SuppliedPhase::Admission,
            index,
            package.checked().scope().types(),
            operand.value_type(),
            &value,
        ) {
            return stopped(index, failure);
        }
        if let Operand::Literal { value: literal, .. } = operand {
            match planned_equality(&value, literal, ctx.bounds(), ctx.builder()) {
                Outcome::Completed(true) => {}
                Outcome::Completed(false) | Outcome::Stopped(Stop::Semantic(_)) => {
                    return Ok(Admission::Refused(index))
                }
                Outcome::Stopped(stop) => return Err(crate::execute::stop_refusal(ctx, stop)),
            }
        }
        admitted.push(value);
    }
    let [left, right] = <[Value; 2]>::try_from(admitted).map_err(|_| fault("two-operands"))?;
    Ok(Admission::Admitted(Box::new([left, right])))
}

/// What a supplied-phase failure of the operand at `index` settles: an input
/// refusal, a pre-call limit stop, or a refusal of the replay.
fn stopped(index: usize, failure: SuppliedFailure) -> Result<Admission, ReplayRefusal> {
    match failure {
        SuppliedFailure::Stop(stop) => {
            if stop.limit().is_some() {
                Ok(Admission::Stopped(stop))
            } else if matches!(stop.cause, SuppliedCause::Input { .. }) {
                Ok(Admission::Refused(index))
            } else {
                Err(ReplayRefusal::Supplied(stop))
            }
        }
        SuppliedFailure::Unsupported(stop) => Err(ReplayRefusal::UnsupportedHelper(stop)),
        SuppliedFailure::Fault(fault) => Err(ReplayRefusal::Fault(fault)),
    }
}

/// FSL's exact equality.
enum Exact {
    Outcome(EqualityOutcome),
    Stopped(Box<fsl_foundation::stop_record::StopRecord>),
}

/// The kernel's equality relation on `left` and `right` under the claim's
/// `limits` and the route's cancellation handle and builder storage: the
/// verdict under `operator` (`NotEqual` negates `Equal`). A value limit or
/// cancellation is FSL's exact-evaluation stop (row F-5).
///
/// The bounded kernel keeps no occurrence-pair counter, and the pair count is
/// diagnostic only (FR-358, FSpec FR-149): the exact outcome carries none.
fn exact_equality(
    left: &Value,
    right: &Value,
    operator: EqualityOperator,
    limits: ValueLimits,
    ctx: &EvalContext<'_>,
) -> Result<Exact, ReplayRefusal> {
    let bounds = Bounds::new(limits, ctx.bounds().cancel().clone());
    let verdict = match planned_equality(left, right, &bounds, ctx.builder()) {
        Outcome::Completed(verdict) => verdict,
        Outcome::Stopped(Stop::Semantic(_)) => return Err(fault("admitted-operands-compare")),
        Outcome::Stopped(stop) => {
            return match ctx.portable_stop(stop, None) {
                Ok(record) => Ok(Exact::Stopped(record)),
                Err(not_a_stop) => Err(ReplayRefusal::ValueMaterialization(not_a_stop.0)),
            }
        }
    };
    let equal = match operator {
        EqualityOperator::Equal => verdict,
        EqualityOperator::NotEqual => !verdict,
    };
    Ok(Exact::Outcome(EqualityOutcome {
        equal,
        pair_count: None,
    }))
}

/// FR-358: settle a verified composite `bounded_shadow` item.
///
/// `wire`, `claim` and the common steps are as [`replay_composite_parity`]'s;
/// this entry takes no native observation and no operands. `verified` carries
/// the SUCCESS count of the verified run and the refinement evidence. The
/// first matching row settles: V-1 a refinement disagreement (`Failed`), V-2
/// a refinement ceiling (`Incomplete`), V-3 no SUCCESS check (the vacuous
/// `Proved { 0 }`), V-4 an exhaustive refinement with every derived position
/// covered (`Proved`) and V-5 otherwise (`Tested`, never promoted).
///
/// The entry is its route's root, as [`replay_composite_parity`] is.
pub fn settle_verified_shadow(
    wire: ReplayRequestWire,
    packages: &ModelPackageInput,
    claim: CompositeParityClaim,
    verified: VerifiedShadow,
    replay_limits: ReplayLimits,
    cancel: &Cancel,
) -> Result<VerifiedShadowReport, ReplayRefusal> {
    // As in `replay_composite_parity`: the identity precedes decoding.
    let identity_bounds = identity_bounds(cancel);
    let identity_ctx = fsl_replay_spine::route::route_ctx(
        &identity_bounds,
        filament_eval::StorageLimits::default(),
    );
    let identity = CompositeIdentity::new(
        wire.obligation_identity.clone(),
        &claim,
        CompositeEvidence::Verified(verified),
        identity_ctx.bounds(),
        identity_ctx.builder(),
    )
    .map_err(|stop| crate::execute::stop_refusal(&identity_ctx, stop))?;
    let prepared = route(wire, replay_limits, cancel).and_then(|(request, bounds)| {
        let mut ctx =
            fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
        prepare(request, packages, &claim, replay_limits, &mut ctx)
    });
    let result = match prepared {
        Ok(prepared) => verified_rows(&prepared, verified),
        Err(refusal) => VerifiedShadowResult::Refused(Box::new(refusal)),
    };
    Ok(VerifiedShadowReport::new(identity, result))
}

fn verified_rows(prepared: &Prepared, verified: VerifiedShadow) -> VerifiedShadowResult {
    match verified.refinement {
        Refinement::Disagreed => VerifiedShadowResult::Disagreed,
        Refinement::CeilingReached => VerifiedShadowResult::Incomplete {
            stage: IncompleteStage::RefinementCeiling,
        },
        Refinement::Exhausted | Refinement::NotExhausted if verified.success_checks == 0 => {
            VerifiedShadowResult::Vacuous
        }
        Refinement::Exhausted if prepared.covered => VerifiedShadowResult::Proved {
            success_checks: verified.success_checks,
        },
        Refinement::Exhausted | Refinement::NotExhausted => VerifiedShadowResult::Tested,
    }
}
