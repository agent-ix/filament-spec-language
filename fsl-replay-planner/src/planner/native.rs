// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSL FR-1044's native composition backend: an `assume-guarantee`
//! composition item of an analyze run settles by rule AG-1 (FSpec FR-176)
//! from the records its own premise items settled with, the same rule the
//! planner route applies to a settlement request. The run supplies no pool,
//! no `discharges` and no environment record; each `component-guarantee`
//! slot is filled by its premise item's record, made under the empty
//! assumption set.

use std::collections::BTreeMap;

use fsl_replay_base::proof_result::CertificationPolicy;
use fsl_replay_settle::TerminalRecord;
use ix_trace_rs::implements;
use serde_json::{Map, Value};

use super::ag1::RunBinding;
use super::declaration::{ItemRole, PlannerDeclaration, SlotBacking};
use super::item::PremiseItem;
use super::key::SlotKey;
use super::request::{ItemRef, PremiseResult, RequestSlot, SettlementRequest, SlotFill};
use super::settle::{settle_declared_under, Budget, PlannerResult, SettleRefusal};

/// The backend that answers an `assume-guarantee` composition item natively.
pub const NATIVE_COMPOSITION_BACKEND: &str = "fsl-composition";

/// One premise item's record, by the `component-guarantee` slot it fills.
#[derive(Debug)]
pub struct NativePremise {
    /// The premise item's FR-331 request position in the run.
    pub request_index: u64,
    /// The record the premise item settled with.
    pub record: TerminalRecord,
    /// The premise item's certificate document, when it carries one: the
    /// discharge record names the content digest of its canonical bytes.
    pub certificate: Option<Value>,
    /// A `refuted` premise item's FR-331 `counterexamples` entry, whose
    /// counterexample the run replayed: the real-counterexample test reads
    /// it (FSpec FR-176 "Failed component check").
    pub counterexamples: Option<Value>,
}

impl NativePremise {
    /// The result the slot is filled with: the record, beside the members
    /// of the premise's FR-331 result pair the composition reads.
    fn into_result(self, key: super::key::ItemKey) -> PremiseResult {
        let mut wire = Map::new();
        if let Some(certificate) = self.certificate {
            let mut result = Map::new();
            result.insert("certificate".to_owned(), certificate);
            wire.insert("result".to_owned(), Value::Object(result));
        }
        if let Some(counterexamples) = self.counterexamples {
            wire.insert("counterexamples".to_owned(), counterexamples);
        }
        let mut premise = PremiseResult::from_record(
            PremiseItem {
                key,
                request_index: self.request_index,
                bounds: Vec::new(),
            },
            self.record,
        );
        premise.wire = (!wire.is_empty()).then_some(Value::Object(wire));
        premise
    }
}

/// Settle `declaration`, an acyclic `assume-guarantee` composition, from the
/// records of its premise items, keyed by slot index. `run` binds the
/// analyze request's digest and the subject documents' digests.
///
/// # Errors
///
/// The planner's settlement refusal, or [`SettleRefusal::UnsupportedRule`]
/// for a declaration that is not a composition.
#[implements("FR-1044-AC-2", "FR-1044-AC-19", "FSpec-FR-489-AC-15")]
pub fn settle_native(
    declaration: PlannerDeclaration,
    mut premises: BTreeMap<usize, NativePremise>,
    run: RunBinding,
    policy: CertificationPolicy,
) -> Result<PlannerResult, SettleRefusal> {
    if declaration.role != ItemRole::Composition {
        return Err(SettleRefusal::UnsupportedRule);
    }
    let slots = declaration
        .slots
        .iter()
        .enumerate()
        .map(|(index, derived)| {
            let fill = match (&derived.backing, &derived.key, premises.remove(&index)) {
                (SlotBacking::Item, SlotKey::Item(key), Some(premise)) => {
                    SlotFill::Result(Box::new(premise.into_result(key.clone())))
                }
                _ => SlotFill::Unfilled,
            };
            RequestSlot {
                role: derived.role,
                fill,
            }
        })
        .collect();
    let request = SettlementRequest {
        context: None,
        held_scope: None,
        package: declaration.package.clone(),
        original_request: Value::Null,
        item: ItemRef {
            role: ItemRole::Composition,
            node: declaration.node.clone(),
        },
        slots,
        guarantees: Vec::new(),
        fixed_point: None,
        fixed_point_comparisons: 0,
        fixed_point_exhausted: false,
        discharges: Vec::new(),
        max_work: None,
        admission_budget: Budget::default().max_work,
        run,
        declaration,
    };
    settle_declared_under(&request.declaration, &request, Budget::default(), policy)
}
