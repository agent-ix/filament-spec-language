// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-036 PA-24, FSpec FR-352 "Protocol-analysis result": the
//! `native-run-result/2` record of one local-projection or realizability
//! result, its writer and its strict reader.
//!
//! The record carries the result's key, its FR-360 label with the FR-241,
//! FR-242 and FR-243 axes, its FR-331 result entry and, on a decisive
//! counterexample, its FR-351 record (FR-574). It does not carry the
//! projected graph, the strategy table or the counterexample body. A request
//! refused before analysis and an engine failure return no result and so
//! have no record.

use filament_contract_model::CheckedNodeId;
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};
use serde_json::value::RawValue;

use super::wire::{present, RunResultFormat};
use super::{
    read_typed, NativeRunReadError, ProtocolAnalysisKind, ProtocolAnalysisSettlement,
    ProtocolIncompleteCause, ProtocolInconclusiveCause, ProtocolRecordError,
    ProtocolSettlementEntry,
};
use crate::proof_result::protocol_key::ProtocolAnalysisKey;
use crate::proof_result::verdict_label::{Execution, ResultLabel, Truth};
use crate::proof_result::SettlementBasis;
use crate::result::terminal_data::ModelCheckLimit;
use crate::result::wire::witness_record::ProtocolWitnessWire;
use crate::result::{CauseCodecError, SeparatingWitnessRecord};

/// The kind of `key`'s analysis.
fn kind_of(key: &ProtocolAnalysisKey) -> ProtocolAnalysisKind {
    match key {
        ProtocolAnalysisKey::Projection(_) => ProtocolAnalysisKind::LocalProjection,
        ProtocolAnalysisKey::Realizability(_) => ProtocolAnalysisKind::Realizability,
    }
}

/// A FSpec FR-352 protocol-analysis record: the result of one
/// local-projection or realizability analysis. Writing one and reading it
/// back restores an equal record.
#[derive(Clone, Debug)]
pub struct ProtocolAnalysisRecord {
    key: ProtocolAnalysisKey,
    label: ResultLabel,
    execution: Execution,
    truth: Truth,
    settlement: ProtocolSettlementEntry,
    basis: SettlementBasis,
    witness: Option<ProtocolWitnessWire>,
}

impl ProtocolAnalysisRecord {
    /// The record of a result whose key is `key` and whose FR-573
    /// settlement is `settlement`; `witness` is the counterexample's FR-351
    /// record, present exactly for a decisive basis.
    ///
    /// # Errors
    ///
    /// [`ProtocolRecordError`] when the settlement is not a protocol
    /// analysis's, the witness disagrees with the basis or is not of the
    /// protocol family, or the record breaks a rule the strict reader
    /// enforces.
    pub fn new(
        key: ProtocolAnalysisKey,
        settlement: &ProtocolAnalysisSettlement,
        witness: Option<&SeparatingWitnessRecord>,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, ProtocolRecordError> {
        let w = fsl_foundation::identity_text::WireLimits::new(bounds, storage);
        if settlement.basis.is_decisive() != witness.is_some() {
            return Err(ProtocolRecordError::BasisWitness);
        }
        let entry = ProtocolSettlementEntry::of(&settlement.value, max_depth(&key))?;
        let record = Self {
            label: settlement.label,
            execution: settlement.execution,
            truth: settlement.truth,
            basis: settlement.basis,
            settlement: entry,
            witness: witness
                .map(|witness| ProtocolWitnessWire::of(witness, &w))
                .transpose()?,
            key,
        };
        record
            .validate(&w)
            .map_err(|refusal| ProtocolRecordError::Refused(Box::new(refusal)))?;
        Ok(record)
    }

    /// The analysis kind.
    #[must_use]
    pub fn kind(&self) -> ProtocolAnalysisKind {
        kind_of(&self.key)
    }

    /// The derived-artifact key.
    #[must_use]
    pub fn key(&self) -> &ProtocolAnalysisKey {
        &self.key
    }

    /// The FR-360 label.
    #[must_use]
    pub fn label(&self) -> ResultLabel {
        self.label
    }

    /// The FR-241 execution disposition.
    #[must_use]
    pub fn execution(&self) -> Execution {
        self.execution
    }

    /// The FR-242 truth disposition.
    #[must_use]
    pub fn truth(&self) -> Truth {
        self.truth
    }

    /// The FR-243 settlement basis.
    #[must_use]
    pub fn basis(&self) -> SettlementBasis {
        self.basis
    }

    /// The FR-331 result entry.
    #[must_use]
    pub fn settlement(&self) -> &ProtocolSettlementEntry {
        &self.settlement
    }

    /// Whether the record carries an FR-351 record.
    #[must_use]
    pub fn has_witness(&self) -> bool {
        self.witness.is_some()
    }

    /// The deciding node of the FR-351 record.
    #[must_use]
    pub fn deciding_node(&self) -> Option<CheckedNodeId> {
        self.witness
            .as_ref()
            .and_then(ProtocolWitnessWire::deciding_node)
    }

    /// The trace position of the FR-351 record.
    #[must_use]
    pub fn trace_position(&self) -> Option<u64> {
        self.witness
            .as_ref()
            .and_then(ProtocolWitnessWire::trace_position)
    }

    /// Whether the record's FR-351 record is `record` on the wire: the same
    /// deciding element, value path and trace position.
    ///
    /// # Errors
    ///
    /// Returns the original output-owner denial or typed witness comparison failure.
    #[implements("FSpec-FR-352-AC-14", "FR-574-AC-8")]
    pub fn witness_is(
        &self,
        record: &SeparatingWitnessRecord,
        owner: &mut fsl_foundation::budget::OutputAdmission,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<bool, CauseCodecError> {
        match self.witness.as_ref() {
            Some(witness) => witness.equal_record_using(record, owner, bounds, storage),
            None => Ok(false),
        }
    }

    /// This record as RFC 8785 `native-run-result/2` bytes.
    ///
    /// # Errors
    ///
    /// [`ProtocolRecordError`] when the record does not encode, which no
    /// record built by [`Self::new`] or read by the strict reader does.
    pub fn to_bytes(&self) -> Result<Vec<u8>, ProtocolRecordError> {
        let document = DocumentWire {
            format: RunResultFormat::new(),
            analysis: AnalysisWire {
                kind: self.kind(),
                key: RawValue::from_string(self.key.to_json()?)?,
                label: self.label,
                execution: self.execution,
                truth: self.truth,
                settlement: self.settlement.clone(),
            },
            basis: self.basis,
            witness: self.witness.clone(),
        };
        let json = serde_json::to_vec(&document)?;
        let parsed = filament_canonical::read(&json, u64::MAX)?;
        Ok(filament_canonical::to_vec(
            &parsed.root(),
            filament_canonical::Limits::new(u64::MAX),
        )?)
    }

    /// Read a protocol-analysis document whose identifier the caller has
    /// already checked, refusing with a located diagnostic naming the member
    /// (FSpec FR-352 "Protocol-analysis result").
    pub(super) fn read(bytes: &[u8]) -> Result<Self, NativeRunReadError> {
        let document: DocumentWire = read_typed(bytes)?;
        let analysis = document.analysis;
        let key = ProtocolAnalysisKey::from_json(analysis.key.get())
            .map_err(NativeRunReadError::AnalysisKey)?;
        if analysis.kind != kind_of(&key) {
            return Err(invalid("analysis.kind", "the kind is not the key's kind"));
        }
        let record = Self {
            key,
            label: analysis.label,
            execution: analysis.execution,
            truth: analysis.truth,
            settlement: analysis.settlement,
            basis: document.basis,
            witness: document.witness,
        };
        // The stored-document reader has no caller route: its identity reads
        // run under the fixed serde wire limits.
        let (bounds, storage) = crate::shared_wire::serde_context();
        record.validate(&fsl_foundation::identity_text::WireLimits::new(bounds, storage))?;
        Ok(record)
    }

    /// The rules of FSpec FR-352 "Protocol-analysis result" beyond the
    /// closed member shapes.
    #[implements("FSpec-FR-352-AC-15")]
    fn validate(
        &self,
        w: &fsl_foundation::identity_text::WireLimits<'_>,
    ) -> Result<(), NativeRunReadError> {
        use Execution as E;
        use ResultLabel as L;
        use SettlementBasis as B;
        use Truth as T;
        match (self.label, self.execution, self.truth, self.basis) {
            (L::Failed, E::Failed, _, _) => {
                return Err(invalid(
                    "analysis.execution",
                    "an engine failure has no protocol-analysis record",
                ));
            }
            (L::Proved, E::Completed, T::Satisfied, B::ClosedScope)
            | (L::Refuted, E::Completed, T::Violated, B::DecisiveCounterexample)
            | (L::Inconclusive, E::Completed, T::Pending, B::Unsettled)
            | (L::Unsupported, E::Unsupported, T::Unavailable, B::Unavailable)
            | (L::Failed, E::ResourceIncomplete, T::Unavailable, B::Unavailable) => {}
            _ => {
                return Err(invalid(
                    "analysis.label",
                    "label, execution, truth and basis are not one FR-360 combination",
                ));
            }
        }
        if self.settlement.label() != self.label {
            return Err(invalid(
                "analysis.settlement.result",
                "the result does not correspond to the label",
            ));
        }
        match &self.settlement {
            ProtocolSettlementEntry::Inconclusive { cause } => {
                if !cause.admitted_for(self.kind()) {
                    return Err(invalid(
                        "analysis.settlement.cause",
                        "the cause is not admitted for the record's kind",
                    ));
                }
                if let ProtocolInconclusiveCause::BoundReached { depth } = cause {
                    if *depth != max_depth(&self.key) {
                        return Err(invalid(
                            "analysis.settlement.cause.depth",
                            "the depth is not the key's max_depth",
                        ));
                    }
                }
            }
            ProtocolSettlementEntry::Unsupported { diagnostic } => {
                diagnostic.node().map_err(|_| {
                    invalid(
                        "analysis.settlement.diagnostic.detail.node",
                        "the node is not a node id's canonical text",
                    )
                })?;
            }
            ProtocolSettlementEntry::Incomplete {
                cause: ProtocolIncompleteCause::LimitReached { limit, setting, .. },
            } if ModelCheckLimit::from_wire(limit, setting).is_none() => {
                return Err(invalid(
                    "analysis.settlement.cause.setting",
                    "the setting must raise the named model-check limit",
                ));
            }
            ProtocolSettlementEntry::Incomplete {
                cause: ProtocolIncompleteCause::Stopped { stop },
            } if stop
                .setting
                .and_then(ModelCheckLimit::native_search_limit)
                .is_some_and(|limit| limit.stop_record(0, None).cause != stop.cause) =>
            {
                return Err(invalid(
                    "analysis.settlement.cause.stop.setting",
                    "the stop cause must agree with the native search setting",
                ));
            }
            ProtocolSettlementEntry::Proved { .. }
            | ProtocolSettlementEntry::Refuted {}
            | ProtocolSettlementEntry::Incomplete { .. } => {}
        }
        match &self.witness {
            Some(witness) if self.basis.is_decisive() => witness.validate(w)?,
            None if !self.basis.is_decisive() => {}
            _ => return Err(invalid("witness", "presence disagrees with basis")),
        }
        Ok(())
    }
}

fn invalid(member: &'static str, reason: &'static str) -> NativeRunReadError {
    NativeRunReadError::invalid(member, reason)
}

fn max_depth(key: &ProtocolAnalysisKey) -> u64 {
    match key {
        ProtocolAnalysisKey::Projection(key) => key.bounds.max_depth,
        ProtocolAnalysisKey::Realizability(key) => key.bounds.max_depth,
    }
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct DocumentWire {
    format: RunResultFormat,
    analysis: AnalysisWire,
    basis: SettlementBasis,
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    witness: Option<ProtocolWitnessWire>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct AnalysisWire {
    kind: ProtocolAnalysisKind,
    key: Box<RawValue>,
    label: ResultLabel,
    execution: Execution,
    truth: Truth,
    settlement: ProtocolSettlementEntry,
}
