// SPDX-License-Identifier: AGPL-3.0-or-later
//! The checked protocol terms a conformance recording reads (FR-400 rule 3):
//! analysis states plain facts about a protocol, and only this module turns
//! them into provider records.

use filament_checked::construct;
use filament_checked::model::protocol::{
    CausalEdge, CheckedBinder, CheckedControlTree, CheckedDeadline, CheckedFifoOrdering,
    CheckedOwner, CheckedSlotBinder, CheckedVia, EdgeKind, Port, ProtocolNodeId,
};
use filament_exact::ValueType;
use filament_semantic_value::protocol::ProtocolNodeKind;
use ix_trace_rs::implements;

/// One control of a package recording; its node id is its position in
/// [`PackageRecordingFacts::controls`].
#[derive(Debug)]
pub struct PackageRecordingControl {
    /// The construct the control is.
    pub kind: ProtocolNodeKind,
    /// The authored name or case label.
    pub name: String,
    /// The authored path from the root.
    pub path: Vec<String>,
    /// The child controls, in order.
    pub children: Vec<ProtocolNodeId>,
}

/// The slot binder one control introduces.
#[derive(Debug)]
pub struct PackageRecordingBinder {
    /// The control that introduces the binder.
    pub node: ProtocolNodeId,
    /// The binder's name.
    pub name: String,
    /// The binder's value type.
    pub value_type: ValueType,
}

/// One admitted causal edge, over the recording's control ids.
#[derive(Debug)]
pub struct PackageRecordingEdge {
    /// The edge's kind.
    pub kind: EdgeKind,
    /// The source control and port.
    pub from: (ProtocolNodeId, Port),
    /// The target control and port.
    pub to: (ProtocolNodeId, Port),
}

/// What an admitted package protocol states for its recording.
#[derive(Debug)]
pub struct PackageRecordingFacts {
    /// The controls, in node-id order. The finish node takes the next id.
    pub controls: Vec<PackageRecordingControl>,
    /// The value type of the `over` binder.
    pub over_type: ValueType,
    /// The binders the controls introduce, in slot order.
    pub binders: Vec<PackageRecordingBinder>,
    /// The value type of the `finish` binder.
    pub finish_binder_type: ValueType,
    /// Each owned control with its role's index.
    pub owners: Vec<(ProtocolNodeId, usize)>,
    /// Each communicating control with its channel's name.
    pub vias: Vec<(ProtocolNodeId, String)>,
    /// The causal edges, in relation order.
    pub edges: Vec<PackageRecordingEdge>,
}

/// The checked records of one package recording.
#[derive(Debug)]
pub struct PackageRecordingTerms {
    /// The control tree.
    pub controls: CheckedControlTree,
    /// The slot binders: `over`, then the controls' binders, then `finish`.
    pub binders: Vec<CheckedSlotBinder>,
    /// The control owners.
    pub owners: Vec<CheckedOwner>,
    /// The channel uses.
    pub vias: Vec<CheckedVia>,
    /// The causal edges.
    pub edges: Vec<CausalEdge>,
}

/// Build the checked records of an admitted package protocol's recording.
#[implements("FR-990-AC-12", "FR-990-AC-14")]
pub fn package_recording_terms(facts: PackageRecordingFacts) -> PackageRecordingTerms {
    let PackageRecordingFacts {
        controls,
        over_type,
        binders,
        finish_binder_type,
        owners,
        vias,
        edges,
    } = facts;
    let finish = ProtocolNodeId::new(controls.len());
    let controls = controls
        .into_iter()
        .enumerate()
        .map(|(index, control)| {
            construct::checked_control(
                ProtocolNodeId::new(index),
                control.kind,
                control.name,
                control.path,
                control.children,
                false,
            )
        })
        .collect();
    let over = construct::checked_slot_binder("over".to_owned(), over_type, None, false);
    let introduced = binders.into_iter().map(|binder| {
        construct::checked_slot_binder(binder.name, binder.value_type, Some(binder.node), true)
    });
    let finish =
        construct::checked_slot_binder("finish".to_owned(), finish_binder_type, Some(finish), true);
    PackageRecordingTerms {
        controls: construct::checked_control_tree(controls),
        binders: std::iter::once(over)
            .chain(introduced)
            .chain([finish])
            .collect(),
        owners: owners
            .into_iter()
            .map(|(node, role)| construct::checked_owner(node, role))
            .collect(),
        vias: vias
            .into_iter()
            .map(|(node, channel)| construct::checked_via(node, channel))
            .collect(),
        edges: edges
            .into_iter()
            .map(|edge| {
                construct::causal_edge(
                    edge.kind,
                    construct::protocol_port(edge.from.0, edge.from.1),
                    construct::protocol_port(edge.to.0, edge.to.1),
                )
            })
            .collect(),
    }
}

/// The deadline of an admitted await or compensation window.
pub fn package_deadline(lower: u64, upper: u64) -> CheckedDeadline {
    construct::checked_deadline(lower, upper)
}

/// The key binder a source recording keeps for a FIFO channel, its type
/// copied under `bounds` and `storage`.
///
/// # Errors
///
/// The [`filament_exact::Stop`] of copying the type.
pub fn recording_fifo_binder(
    fifo: &CheckedFifoOrdering,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<CheckedBinder, filament_exact::Stop> {
    Ok(construct::checked_binder(
        fifo.binder().to_owned(),
        fifo.value_type().checked_copy(bounds, storage)?,
    ))
}
