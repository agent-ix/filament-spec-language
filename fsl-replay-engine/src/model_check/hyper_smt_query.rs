// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-315 "Hyper self-composition queries": `encode_hyper_query` and the
//! query it returns. Its request and the identity of the product a query
//! encodes are in `hyper_smt_outcome`.

use fsl_eval::{
    context::EvalContext,
    smt::{encode_hyper_script, HyperScriptRequest, SmtEncodingRefusal, SmtQueryKind},
};

use fsl_replay_base::model_check::hyper_smt_outcome::{HyperProductIdentity, HyperQueryRequest};

/// An encoded query of an HP-2 product.
#[derive(Debug, Eq, PartialEq)]
pub struct HyperQuery {
    /// The product and instance the script encodes.
    pub product: HyperProductIdentity,
    /// The query kind.
    pub kind: SmtQueryKind,
    /// The canonical SMT-LIB 2 script.
    pub script: Vec<u8>,
}

/// Encode the query `kind` of the HP-2 product and instance `request` names
/// (FR-315 "Hyper self-composition queries").
///
/// The identity checks run first, in the order of
/// [`HyperProductIdentity::of`], which this call computes before it writes
/// any script and returns as [`HyperQuery::product`]. The encoding's own
/// stages follow, on one route over `request.bounds` with its own builder
/// storage.
///
/// # Errors
///
/// [`SmtEncodingRefusal`], with the code of FR-315's table, naming the
/// construct and its locus; no script is written.
pub fn encode_hyper_query(
    request: HyperQueryRequest<'_>,
    kind: SmtQueryKind,
) -> Result<HyperQuery, SmtEncodingRefusal> {
    let mut ctx =
        fsl_replay_spine::route::route_ctx(request.bounds, filament_eval::StorageLimits::default());
    encode_hyper_query_in(request, kind, &mut ctx)
}

/// Encode the same FR-315 query under an existing admitted execution owner.
///
/// # Errors
///
/// Returns the original native refusal without a partial query.
pub fn encode_hyper_query_in(
    request: HyperQueryRequest<'_>,
    kind: SmtQueryKind,
    ctx: &mut EvalContext<'_>,
) -> Result<HyperQuery, SmtEncodingRefusal> {
    if !std::ptr::eq(request.bounds, ctx.bounds()) {
        return Err(SmtEncodingRefusal::fault(
            "the hyper query uses its admitted bounds",
        ));
    }
    let product = HyperProductIdentity::of(&request, ctx)?;
    let HyperQueryRequest {
        clause,
        subjects,
        instance,
        bounds: _,
        encoding,
    } = request;
    let evaluator_clause = clause;
    let script = encode_hyper_script(HyperScriptRequest {
        clause: evaluator_clause,
        subjects,
        instance,
        ctx,
        encoding,
        kind,
    })?;
    Ok(HyperQuery {
        product,
        kind,
        script,
    })
}
