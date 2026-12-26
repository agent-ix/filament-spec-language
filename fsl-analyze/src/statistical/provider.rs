// SPDX-License-Identifier: AGPL-3.0-or-later
//! EN-4's FR-331 provider entry (FR-280): the items of a provider request
//! routed to EN-4, run over the run's `CheckedPackage` and settled by
//! FR-192's one map.
//!
//! The entry reads the checked package a [`StatisticalRequest`]'s subject
//! carries and takes no `EmittedPackage`: S4 refuses to emit a package that
//! holds a probabilistic claim (FR-185), so an entry that read an emitted
//! package could serve no EN-4 item.
//!
//! `analyze` (FR-281) settles an EN-4 item by the same two calls,
//! `check_statistical` and FR-192's map, in `analyze::items`. The two paths
//! are held equal by test, not by sharing code: the `Service` item's record
//! from `analyze` equals the one [`serve_items`] returns (FR-280-AC-5,
//! TC-761 step 4).

use fsl_eval::context::EvalContext;
use fsl_foundation::{BackendId, RequestIndex};
use fsl_replay::settle::{
    settle_statistical, settle_statistical_refusal, statistical_terminal_record, UnsettledRefusal,
};
use fsl_replay::statistical::{StatisticalRecord, SubjectLimits};
use fsl_replay::TerminalRecord;
use ix_trace_rs::implements;

use super::manifest::BACKEND_ID;
use super::{check_statistical, StatisticalRequest};

/// One item routed to EN-4: its position in the provider request and the
/// statistical request built from its claim and the request's settings.
pub struct RoutedItem<'a> {
    /// The item's position in the provider request.
    pub index: RequestIndex,
    /// The item's request; its subject holds the run's `CheckedPackage`.
    pub request: StatisticalRequest<'a>,
}

/// FR-280: settle one EN-4 request over the checked package its subject
/// holds.
///
/// # Errors
///
/// [`UnsettledRefusal`] for a refusal FR-192 settles with no terminal record
/// (`NotStatistical`, `RequiresBound`, `Admission`, `Symmetry`): the caller
/// reports it.
#[implements("FR-280-AC-5")]
pub fn serve_request(
    request: StatisticalRequest<'_>,
    ctx: &mut EvalContext<'_>,
) -> Result<StatisticalRecord, UnsettledRefusal> {
    let simulation = &request.subject.simulation;
    let expansion = simulation.limits.expansion;
    match check_statistical(request, ctx) {
        Ok(outcome) => {
            let value_limits = ctx.bounds().limits();
            settle_statistical(
                outcome,
                SubjectLimits {
                    expansion,
                    meter: value_limits,
                },
                ctx.route(),
            )
        }
        Err(refusal) => settle_statistical_refusal(refusal, ctx.route()),
    }
}

/// FR-280: the entry for the items of a provider request routed to EN-4. It
/// returns, for each item in order, its FR-331 terminal record naming EN-4,
/// or the unsettled refusal for an item FR-192 gives no record.
#[implements("FR-280-AC-5")]
pub fn serve_items(
    items: Vec<RoutedItem<'_>>,
    ctx: &mut EvalContext<'_>,
) -> Vec<Result<TerminalRecord, UnsettledRefusal>> {
    items
        .into_iter()
        .map(|item| {
            serve_request(item.request, ctx).map(|record| {
                statistical_terminal_record(record, item.index, BackendId::new(BACKEND_ID))
            })
        })
        .collect()
}
