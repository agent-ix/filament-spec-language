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
use super::{function_target, lookup, recompile, request_limits, ReplayRefusal};
use crate::bounds::ReplayLimits;
use crate::request::decoder::ReplayRequestWire;
use crate::request::ReplayRequest;
use crate::scalar::{
    compare, OperatorClaim, OperatorIdentity, OperatorParityReport, OperatorParityResult,
};
use crate::target::ReplayEntry;
use fsl_package_base::ObligationIdentity;
use ix_trace_rs::implements;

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
/// as [`crate::replay`](fn@crate::replay) takes it.
pub fn replay_operator_parity(
    wire: ReplayRequestWire,
    packages: &ModelPackageInput,
    claim: OperatorClaim,
    replay_limits: ReplayLimits,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> OperatorParityReport {
    let obligation = wire.obligation_identity.clone();
    let identity = claim.identity(obligation);
    let request = match crate::request::decoder::decode(wire, replay_limits) {
        Ok(request) => request,
        Err(refusal) => {
            return OperatorParityReport::new(
                identity,
                OperatorParityResult::Refused(Box::new(refusal.into())),
            );
        }
    };
    let result = match settle(&request, packages, &identity, replay_limits, output_owner) {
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
) -> Result<(), ScalarIdentityMismatch> {
    let recomputed =
        parity_obligation(&preimage_of(claim)).map_err(ScalarIdentityMismatch::Encoding)?;
    if recomputed == claimed {
        Ok(())
    } else {
        Err(ScalarIdentityMismatch::Obligation {
            claimed,
            recomputed,
        })
    }
}

/// The O-09 preimage of an operator claim: one range-domain argument per
/// operand.
pub(super) fn preimage_of(claim: &OperatorIdentity) -> ParityPreimage {
    let (first, second) = claim.operation.operands();
    ParityPreimage {
        node: claim.node.clone(),
        occurrence: claim.occurrence.clone(),
        obligation_kind: claim.obligation_kind.clone(),
        arguments: std::iter::once(first)
            .chain(second)
            .map(|operand| ParityArgument {
                identity: operand.identity.clone(),
                domain: Domain::Range(operand.range.clone()),
            })
            .collect(),
    }
}

#[implements("FR-357-AC-11")]
fn settle(
    request: &ReplayRequest,
    packages: &ModelPackageInput,
    claim: &OperatorIdentity,
    replay_limits: ReplayLimits,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<OperatorParityResult, ReplayRefusal> {
    let function_name = function_target(request, ReplayEntry::ReplayOperatorParity)?;
    let limits = request_limits(
        request.stage_limits(),
        request.accounting_limits(),
        replay_limits,
    )?;
    crate::execute::admit_function_source_observation(
        request,
        limits.observation,
        &filament_exact::Cancel::new(),
        output_owner,
    )?;
    let compiled = recompile(request, packages, &limits)?;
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
    check_node_operands(node, &claim.node, &claim.operation)?;
    verify_obligation(claim, request.obligation_identity())
        .map_err(|mismatch| ReplayRefusal::ScalarIdentity(Box::new(mismatch)))?;
    compare(claim, super::consumed).map_err(ReplayRefusal::Fault)
}
