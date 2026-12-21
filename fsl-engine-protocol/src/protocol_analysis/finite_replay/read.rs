// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fund the original closed trace reader and retain its first structural defect.
use super::{SuppliedStep, TraceDefect, Value};
use filament_canonical::{Node, Reservation, ReservationDenied, ReservationRequest};
use filament_exact::{Stop, StorageLease};
use fsl_eval::context::EvalContext;
use ix_trace_rs::implements;
use std::mem::size_of;

/// Strict trace reading distinguishes a defect from an interrupted read.
#[derive(Debug)]
pub enum TraceReadError {
    /// Original wire defect and pointer.
    Defect(TraceDefect),
    /// A value-limit, storage or physical stop of the route, unchanged.
    Stopped(Stop),
    /// The item's cancellation source.
    Cancelled(filament_exact::CancelCause),
    /// A reservation or representation invariant failed.
    Broken,
}

impl From<Stop> for TraceReadError {
    #[implements("FR-941-AC-15")]
    fn from(stop: Stop) -> Self {
        match stop {
            Stop::Cancelled { cause } => Self::Cancelled(cause),
            stop => Self::Stopped(stop),
        }
    }
}

/// Grow `lease` by `bytes` before they are allocated, after a poll.
#[implements("FR-941-AC-15")]
fn reserve(
    lease: &mut StorageLease,
    bytes: usize,
    ctx: &EvalContext<'_>,
) -> Result<(), TraceReadError> {
    ctx.bounds().poll()?;
    let bytes = u64::try_from(bytes).map_err(|_| TraceReadError::Broken)?;
    let total = lease
        .bytes()
        .checked_add(bytes)
        .ok_or(TraceReadError::Broken)?;
    Ok(lease.resize(total)?)
}

/// The canonical reader's reservations, held until the canonical tree is
/// released.
struct Reader<'a, 'b> {
    ctx: &'a EvalContext<'b>,
    lease: StorageLease,
    first: Option<TraceReadError>,
}

impl Reservation for Reader<'_, '_> {
    #[implements("FR-941-AC-15")]
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.request(ReservationRequest::Capacity { bytes })
    }

    #[implements("FR-941-AC-15")]
    fn request(&mut self, request: ReservationRequest) -> Result<(), ReservationDenied> {
        if self.first.is_some() {
            return Err(ReservationDenied);
        }
        let result = match request {
            ReservationRequest::Work { .. } => {
                self.ctx.bounds().poll().map_err(TraceReadError::from)
            }
            ReservationRequest::Capacity { bytes }
            | ReservationRequest::Initialized { bytes, .. } => {
                reserve(&mut self.lease, bytes, self.ctx)
            }
            _ => Err(TraceReadError::Broken),
        };
        result.map_err(|stop| {
            self.first = Some(stop);
            ReservationDenied
        })
    }
}

/// Reserve the logical serde tree the validated native representation
/// becomes, before it is built. Use an explicit stack so adversarial nesting
/// cannot recurse here. Leave number interpretation and the depth check with
/// the original serde reader.
#[implements("FR-941-AC-15")]
fn materialization(
    document: &filament_canonical::Document,
    lease: &mut StorageLease,
    ctx: &EvalContext<'_>,
) -> Result<(), TraceReadError> {
    let root = document.root();
    let slot = std::mem::size_of_val(&root);
    reserve(lease, slot, ctx)?;
    let mut pending = vec![root];
    while let Some(value) = pending.pop() {
        reserve(lease, size_of::<Value>(), ctx)?;
        match value.node() {
            Node::Array(array) => {
                for child in array {
                    reserve(lease, slot, ctx)?;
                    pending.push(child);
                }
            }
            Node::Object(object) => {
                for (name, child) in object {
                    reserve(
                        lease,
                        slot.saturating_add(size_of::<String>())
                            .saturating_add(name.len()),
                        ctx,
                    )?;
                    pending.push(child);
                }
            }
            Node::Number(number) => reserve(lease, number.text().len(), ctx)?,
            Node::String(text) => reserve(lease, text.len(), ctx)?,
            Node::Null | Node::Bool(_) => {}
        }
    }
    Ok(())
}

/// The document `bytes` hold, with the lease that holds its value tree.
#[implements("FR-941-AC-11", "FR-941-AC-15")]
pub(super) fn document(
    bytes: &[u8],
    ctx: &EvalContext<'_>,
) -> Result<(Value, StorageLease), TraceReadError> {
    #[cfg(feature = "test-support")]
    super::visit(super::Event::Read);
    ctx.bounds().poll()?;
    #[cfg(feature = "test-support")]
    super::visit(super::Event::Parsing);
    let size = u64::try_from(bytes.len()).map_err(|_| TraceReadError::Broken)?;
    let mut reader = Reader {
        ctx,
        lease: ctx.builder().reserve(0)?,
        first: None,
    };
    let mut retained = ctx.builder().reserve(0)?;
    {
        // Reject duplicates before serde collapses them, then release the
        // canonical tree before actually building the replay values.
        let parsed = filament_canonical::read_with_reservation(bytes, size, &mut reader);
        if let Some(stop) = reader.first {
            return Err(stop);
        }
        let parsed = parsed.map_err(|error| TraceReadError::Defect(TraceDefect::parse(error)))?;
        materialization(&parsed, &mut retained, ctx)?;
    }
    drop(reader.lease);
    ctx.bounds().poll()?;
    let value: Value = serde_json::from_slice(bytes)
        .map_err(|_| TraceReadError::Defect(TraceDefect::unreadable()))?;
    Ok((value, retained))
}

/// The steps `prefix` spells. Their table is reserved in `lease`; each
/// step moves its values out of the parsed prefix.
#[implements("FR-941-AC-15")]
pub(super) fn steps(
    prefix: Vec<Value>,
    lease: &mut StorageLease,
    ctx: &EvalContext<'_>,
) -> Result<Vec<SuppliedStep>, TraceReadError> {
    reserve(
        lease,
        prefix.len().saturating_mul(size_of::<SuppliedStep>()),
        ctx,
    )?;
    let mut steps = Vec::with_capacity(prefix.len());
    for (position, step) in prefix.into_iter().enumerate() {
        ctx.bounds().poll()?;
        // The summary is copied out of the parsed step.
        if let Some(summary) = step.get("recovery_summary").and_then(Value::as_str) {
            reserve(lease, summary.len(), ctx)?;
        }
        steps.push(SuppliedStep::read(position, step).map_err(TraceReadError::Defect)?);
    }
    Ok(steps)
}
