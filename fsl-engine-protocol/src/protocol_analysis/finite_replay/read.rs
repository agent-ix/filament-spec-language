// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fund the original closed trace reader and retain its first structural defect.
use super::{PlanLedger, PolicyStateError, SuppliedStep, TraceDefect, Value};
use filament_canonical::{Node, Reservation, ReservationDenied, ReservationRequest};
use ix_trace_rs::implements;
use std::mem::size_of;

/// Strict trace reading distinguishes a defect from an interrupted read.
#[derive(Debug)]
pub enum TraceReadError {
    /// Original wire defect and pointer.
    Defect(TraceDefect),
    /// Original item denial and consumed prefix.
    Accounting(filament_exact::Incomplete),
    /// The item's cancellation source.
    Cancelled(filament_exact::CancelCause),
    /// A reservation or representation invariant failed.
    Broken,
}

#[implements("FR-941-AC-15")]
fn pay(ledger: &PlanLedger, work: usize, bytes: usize) -> Result<(), TraceReadError> {
    fsl_eval::simulation::model::plan_ledger::PlanLedger::finite_replay_charge(ledger, work, bytes)
        .map_err(|error| match error {
            PolicyStateError::Accounting(stop) => TraceReadError::Accounting(stop),
            PolicyStateError::Cancelled(cause) => TraceReadError::Cancelled(cause),
            _ => TraceReadError::Broken,
        })
}

struct Reader<'a> {
    ledger: &'a PlanLedger,
    first: Option<TraceReadError>,
}

impl Reservation for Reader<'_> {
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
            ReservationRequest::Work { units, .. } => pay(self.ledger, units, 0),
            ReservationRequest::Capacity { bytes }
            | ReservationRequest::Initialized { bytes, .. } => pay(self.ledger, 0, bytes),
            _ => Err(TraceReadError::Broken),
        };
        result.map_err(|stop| {
            self.first = Some(stop);
            ReservationDenied
        })
    }
}

/// Admit the logical serde tree from the validated native representation.
/// Use an explicit stack so adversarial nesting cannot recurse here. Leave
/// number interpretation and the depth check with the original serde reader.
#[implements("FR-941-AC-15")]
fn materialization(
    document: &filament_canonical::Document,
    ledger: &PlanLedger,
) -> Result<(), TraceReadError> {
    let root = document.root();
    let slot = std::mem::size_of_val(&root);
    pay(ledger, 1, slot)?;
    let mut pending = vec![root];
    while let Some(value) = pending.pop() {
        pay(ledger, 1, size_of::<Value>())?;
        match value.node() {
            Node::Array(array) => {
                for child in array {
                    pay(ledger, 1, slot)?;
                    pending.push(child);
                }
            }
            Node::Object(object) => {
                let height = (usize::BITS - object.len().leading_zeros()) as usize;
                for (name, child) in object {
                    let comparisons = name
                        .len()
                        .saturating_add(1)
                        .saturating_mul(height.saturating_mul(2).saturating_add(1));
                    pay(
                        ledger,
                        comparisons,
                        slot.saturating_add(size_of::<String>())
                            .saturating_add(name.len()),
                    )?;
                    pending.push(child);
                }
            }
            Node::Number(number) => pay(ledger, number.text().len(), number.text().len())?,
            Node::String(text) => pay(ledger, text.len(), text.len())?,
            Node::Null | Node::Bool(_) => {}
        }
    }
    Ok(())
}

#[implements("FR-941-AC-11", "FR-941-AC-15")]
pub(super) fn document(bytes: &[u8], ledger: &PlanLedger) -> Result<Value, TraceReadError> {
    #[cfg(feature = "test-support")]
    super::visit(super::Event::Read);
    pay(ledger, bytes.len(), bytes.len())?;
    #[cfg(feature = "test-support")]
    super::visit(super::Event::Parsing);
    let size = u64::try_from(bytes.len()).map_err(|_| TraceReadError::Broken)?;
    let mut reader = Reader {
        ledger,
        first: None,
    };
    {
        // Reject duplicates before serde collapses them, then release the
        // canonical tree before actually building the replay values.
        let parsed = filament_canonical::read_with_reservation(bytes, size, &mut reader);
        if let Some(stop) = reader.first {
            return Err(stop);
        }
        let parsed = parsed.map_err(|error| TraceReadError::Defect(TraceDefect::parse(error)))?;
        materialization(&parsed, ledger)?;
    }
    pay(ledger, bytes.len(), 0)?;
    let value: Value = serde_json::from_slice(bytes)
        .map_err(|_| TraceReadError::Defect(TraceDefect::unreadable()))?;
    // The header reader copies the two identity labels.
    for name in ["authority", "identity"] {
        if let Some(label) = value
            .get("identity")
            .and_then(|identity| identity.get(name))
            .and_then(Value::as_str)
        {
            pay(ledger, label.len(), label.len())?;
        }
    }
    Ok(value)
}

#[implements("FR-941-AC-15")]
pub(super) fn steps(
    prefix: Vec<Value>,
    ledger: &PlanLedger,
) -> Result<Vec<SuppliedStep>, TraceReadError> {
    pay(
        ledger,
        0,
        prefix.len().saturating_mul(size_of::<SuppliedStep>()),
    )?;
    let mut steps = Vec::with_capacity(prefix.len());
    for (position, step) in prefix.into_iter().enumerate() {
        pay(ledger, 1, 0)?;
        // Transition and send record move out of the parsed step. The
        // decoded key fits in its base64 spelling and the summary is copied.
        let key = step.get("post_state").and_then(|state| state.get("key"));
        for text in [key, step.get("recovery_summary")]
            .into_iter()
            .flatten()
            .filter_map(Value::as_str)
        {
            pay(ledger, text.len(), text.len())?;
        }
        steps.push(SuppliedStep::read(position, step).map_err(TraceReadError::Defect)?);
    }
    Ok(steps)
}
