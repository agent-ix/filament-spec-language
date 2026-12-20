// SPDX-License-Identifier: AGPL-3.0-or-later
//! Request-only frame selection over native source and proved-package owners.

use filament_contract_model::{CheckedNodeId, CheckedPackageV2};
use filament_exact::Cancel;
use fsl_foundation::exec::Exec;
use fsl_foundation::stop_record::StopRecord;
use fsl_package::UseEmissionBudget;
use fsl_package_base::ObligationIdentity;
use fsl_replay_base::{limits::CallerLimits, target::FrameOperation};
use fsl_replay_certificate_check::execute::recompile::{prepare_frame_source, Recompiled};
use fsl_replay_certificate_check::execute::ReplayRefusal;
use fsl_replay_certificate_check::request::decoder::ReplayRequestWire;
use fsl_replay_spine::spine::call_site::{locate_in_checked, CallSiteRefusal, OperationSite};
use fsl_replay_spine::spine::OperationName;
use fsl_semantics::model::intake::ModelPackageInput;
use ix_trace_rs::implements;

/// Which requested/selected native association did not hold.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FrameReplayAssociationReason {
    /// The operation differs from its original declaring owner.
    Operation,
    /// The full requested obligation differs from the checked frame.
    Obligation,
    /// The original proved package has no matching anchor.
    MissingAnchor,
    /// The original proved package has no matching frame.
    MissingFrame,
    /// More than one proved item matches the selection.
    Ambiguous,
}

/// Original native or selection refusal, association invalidity or cancellation.
#[derive(Debug, thiserror::Error)]
pub enum FrameReplayPreparationRefusal {
    /// The original native admission or source preparation refused.
    #[error("{0}")]
    Native(Box<ReplayRefusal>),
    /// The checked operation selection refused.
    #[error("{0}")]
    Selection(Box<CallSiteRefusal>),
    /// Supplied identities do not associate with the native selected item.
    #[error("frame association refused: {reason:?}")]
    Association {
        /// The typed reason.
        reason: FrameReplayAssociationReason,
        /// The mandatory original obligation.
        requested: ObligationIdentity,
        /// The selected native obligation, when available.
        selected: Option<ObligationIdentity>,
        /// The original operation target.
        requested_operation: Box<FrameOperation>,
        /// The selected declaring operation, when available.
        selected_operation: Option<Box<FrameOperation>>,
    },
    /// The route stopped: the supplied token's cancellation, a deadline or
    /// a value limit of the request, as the route's stop record.
    #[error("frame preparation stopped: {0:?}")]
    Stopped(Box<StopRecord>),
}
impl From<ReplayRefusal> for FrameReplayPreparationRefusal {
    fn from(refusal: ReplayRefusal) -> Self {
        match refusal {
            ReplayRefusal::Stopped(record) => Self::Stopped(record),
            other => Self::Native(Box::new(other)),
        }
    }
}

/// Opaque native preparation retaining genuine checked/emitted and proved owners.
///
/// ```compile_fail
/// use fsl_replay_engine::compile_entry::PreparedFrameReplaySelection;
/// fn fabricate(request: &fsl_replay_certificate_check::request::decoder::ReplayRequestWire) {
///     let _ = PreparedFrameReplaySelection { request };
/// }
/// ```
///
/// ```compile_fail
/// use fsl_replay_engine::compile_entry::PreparedFrameReplaySelection;
/// fn duplicate<'a>(prepared: &PreparedFrameReplaySelection<'a>) {
///     let _: PreparedFrameReplaySelection<'a> = prepared.clone();
/// }
/// ```
pub struct PreparedFrameReplaySelection<'request> {
    request: &'request ReplayRequestWire,
    prepared: Recompiled,
    proved: Box<CheckedPackageV2>,
    site: OperationSite,
    anchor: CheckedNodeId,
    frame: CheckedNodeId,
}
impl<'request> PreparedFrameReplaySelection<'request> {
    /// The exact unchanged original request.
    #[implements("FR-121-AC-39", "FR-121-AC-45")]
    pub fn request(&self) -> &'request ReplayRequestWire {
        self.request
    }
    /// The full checked operation site and declaring owner.
    #[implements("FR-121-AC-39")]
    pub fn site(&self) -> &OperationSite {
        &self.site
    }
    /// The original proved package admitted using genuine native evidence.
    #[implements("FR-121-AC-39", "FR-121-AC-42")]
    pub fn proved_package(&self) -> &CheckedPackageV2 {
        &self.proved
    }
    /// The unique proved anchor in its original document-held form.
    #[implements("FR-121-AC-39")]
    pub fn proved_anchor(&self) -> &CheckedNodeId {
        &self.anchor
    }
    /// The unique proved frame in its original document-held form.
    #[implements("FR-121-AC-39")]
    pub fn proved_frame(&self) -> &CheckedNodeId {
        &self.frame
    }
    /// The same neutral models retained by native preparation.
    #[implements("FR-121-AC-39", "FR-121-AC-46")]
    pub fn model_inputs(&self) -> &ModelPackageInput {
        &self.prepared.packages
    }
    /// Transfer those neutral models and end the original request borrow.
    #[implements("FR-121-AC-46")]
    pub fn into_model_inputs(self) -> ModelPackageInput {
        self.prepared.packages
    }
}

/// Prepare a frame selection from R under caller ceilings and the supplied token.
/// Reads no E, replaces no proving budgets, and dispatches no frame execution.
///
/// # Errors
/// Original native/selection payload, typed association facts or cancellation.
#[implements("FR-121-AC-39", "FR-121-AC-43", "FR-121-AC-44")]
pub fn prepare_frame_replay_selection<'request>(
    request: &'request ReplayRequestWire,
    caller: &CallerLimits,
    cancel: &Cancel,
) -> Result<PreparedFrameReplaySelection<'request>, FrameReplayPreparationRefusal> {
    let bounds = fsl_replay_spine::route::route_bounds(request.value_limits, cancel);
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    let (prepared, proved) = prepare_frame_source::<UseEmissionBudget>(request, caller, &exec)?;
    let operation = request
        .replay_target
        .members
        .frame_operation
        .as_ref()
        .ok_or_else(|| {
            FrameReplayPreparationRefusal::Native(Box::new(ReplayRefusal::Request(
                fsl_replay_base::request::ReplayRequestRefusal::MissingReplayTarget,
            )))
        })?;
    let refusal =
        |reason, site: Option<&OperationSite>| FrameReplayPreparationRefusal::Association {
            reason,
            requested: request.obligation_identity.clone(),
            selected: site.map(|site| site.obligation_identity().clone()),
            requested_operation: Box::new(operation.clone()),
            selected_operation: site.map(|site| Box::new(site.frame_operation.clone())),
        };
    let [model, object] = operation.object.segments() else {
        return Err(refusal(FrameReplayAssociationReason::Operation, None));
    };
    poll(&exec)?;
    let site = locate_in_checked(
        &prepared.checked,
        prepared.package.as_str(),
        &OperationName {
            model: model.clone(),
            object: object.clone(),
            operation: operation.operation.clone(),
        },
        &exec,
    )
    .map_err(FrameReplayPreparationRefusal::Selection)?;
    if &request.obligation_identity != site.obligation_identity() {
        return Err(refusal(
            FrameReplayAssociationReason::Obligation,
            Some(&site),
        ));
    }
    if operation != &site.frame_operation {
        return Err(refusal(
            FrameReplayAssociationReason::Operation,
            Some(&site),
        ));
    }
    let anchor_key = fsl_package::wire_id::structural_id(&site.anchor);
    let frame_key = fsl_package::wire_id::structural_id(&site.frame);
    let mut anchor = None;
    let mut frame = None;
    for (index, node) in proved.graph().nodes().enumerate() {
        #[cfg(test)]
        association_observer::visit(index);
        poll(&exec)?;
        let key = proved.structural_key_at(index);
        let target =
            if key == Some(&anchor_key) && node.semantic_form().as_ref() == "operation_anchor" {
                &mut anchor
            } else if key == Some(&frame_key) && node.semantic_form().as_ref() == "frame" {
                &mut frame
            } else {
                continue;
            };
        if target.replace(node.node_id().into_owned()).is_some() {
            return Err(refusal(
                FrameReplayAssociationReason::Ambiguous,
                Some(&site),
            ));
        }
    }
    let anchor =
        anchor.ok_or_else(|| refusal(FrameReplayAssociationReason::MissingAnchor, Some(&site)))?;
    let frame =
        frame.ok_or_else(|| refusal(FrameReplayAssociationReason::MissingFrame, Some(&site)))?;
    poll(&exec)?;
    Ok(PreparedFrameReplaySelection {
        request,
        prepared,
        proved,
        site,
        anchor,
        frame,
    })
}

#[cfg(test)]
mod association_observer {
    use std::cell::RefCell;

    type Observer = Box<dyn FnMut(usize)>;
    thread_local! {
        static OBSERVER: RefCell<Option<Observer>> = RefCell::new(None);
    }
    pub(super) struct Scope;
    impl Scope {
        pub(super) fn install(observer: impl FnMut(usize) + 'static) -> Self {
            OBSERVER.with(|slot| {
                assert!(slot.borrow().is_none());
                *slot.borrow_mut() = Some(Box::new(observer));
            });
            Self
        }
    }
    impl Drop for Scope {
        fn drop(&mut self) {
            OBSERVER.with(|slot| *slot.borrow_mut() = None);
        }
    }
    pub(super) fn visit(index: usize) {
        OBSERVER.with(|slot| {
            if let Some(observer) = slot.borrow_mut().as_mut() {
                observer(index);
            }
        });
    }
}

#[cfg(test)]
#[path = "frame_selection_tests.rs"]
mod tests;
#[implements("FR-121-AC-43")]
fn poll(exec: &Exec<'_>) -> Result<(), FrameReplayPreparationRefusal> {
    exec.poll().map_err(FrameReplayPreparationRefusal::Stopped)
}
