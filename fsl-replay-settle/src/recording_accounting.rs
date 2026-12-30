// SPDX-License-Identifier: AGPL-3.0-or-later
//! The recording item's accounting owner and the outcome document's accounting view.

use fsl_replay_base::outcome::accounting::ItemAccountingExt as _;
use fsl_foundation::RequestIndex;
use ix_trace_rs::implements;
use serde::Serialize;

use fsl_replay_base::outcome::accounting::{AccountingError, AccountingMethod, AccountingSettlement, ItemAccounting};

/// The original accounting value and the lease that holds its storage.
type Recorded = (Result<ItemAccounting, AccountingError>, filament_exact::StorageLease);

/// Storage reserved before native work for the original finished accounting value.
#[derive(Debug)]
pub struct RecordingAccountingStorage {
    cell: std::sync::Arc<std::sync::OnceLock<Recorded>>,
    lease: filament_exact::StorageLease,
}

/// Immutable original accounting, initialized by consuming its one storage owner.
#[derive(Clone, Debug)]
pub struct RecordedRecordingAccounting {
    cell: std::sync::Arc<std::sync::OnceLock<Recorded>>,
}

impl RecordingAccountingStorage {
    /// Reserve storage for an item's original recording accounting result.
    #[implements("FR-621-AC-42")]
    pub fn prepare<M: fsl_eval::simulation::protocol::MemoryModel>(
        system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
        original: &fsl_eval::simulation::model::ReferenceBudget,
        bounds: &filament_exact::Bounds,
        locus: filament_contract_model::NativeJoinLocus,
    ) -> Result<Self, fsl_replay_base::proof_result::native_prefix_refusal::NativeProtocolPrefixRefusal> {
        let lease = fsl_replay_engine::protocol_analysis::reserve_native_protocol_storage(
            system,
            original,
            bounds,
            std::mem::size_of::<std::sync::OnceLock<Recorded>>()
                .saturating_add(2 * std::mem::size_of::<usize>()),
            locus,
        )?;
        Ok(Self {
            cell: std::sync::Arc::new(std::sync::OnceLock::new()),
            lease,
        })
    }

    /// This uncloneable storage has no other initializer or exposed cell.
    #[implements("FR-621-AC-42")]
    pub fn record(
        self,
        original: Result<ItemAccounting, AccountingError>,
    ) -> RecordedRecordingAccounting {
        self.cell.get_or_init(|| (original, self.lease));
        RecordedRecordingAccounting { cell: self.cell }
    }
}

impl RecordedRecordingAccounting {
    /// Borrow the original accounting result captured by this storage.
    #[implements("FR-621-AC-42")]
    pub fn original(&self) -> &Result<ItemAccounting, AccountingError> {
        // Only record(), which initializes before constructing Self, constructs this type.
        &self
            .cell
            .get()
            .expect("the original accounting storage was initialized")
            .0
    }
}

/// The nested outcome view of the same owned accounting data.
#[derive(Clone, Debug)]
#[doc(hidden)]
pub struct OutcomeAccounting {
    core: Result<Option<ItemAccounting>, AccountingError>,
    original_recording: Option<RecordedRecordingAccounting>,
    omit_partial_failure_err: bool,
}

impl Serialize for OutcomeAccounting {
    #[implements("FR-286-AC-3")]
    #[implements("FR-286-AC-31")]
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        if let Some(original) = &self.original_recording {
            return original
                .original()
                .as_ref()
                .map_err(serde::ser::Error::custom)?
                .serialize(serializer);
        }
        let core = self.core.as_ref().map_err(serde::ser::Error::custom)?;
        let Some(core) = core else {
            return Err(serde::ser::Error::custom(
                "an empty accounting value must be omitted",
            ));
        };
        let value = serde_json::to_value(core).map_err(serde::ser::Error::custom)?;
        value.serialize(serializer)
    }
}

impl OutcomeAccounting {
    /// Borrow the already-built accounting core and its original error.
    #[doc(hidden)]
    pub fn core(&self) -> Result<Option<&ItemAccounting>, &AccountingError> {
        self.core.as_ref().map(Option::as_ref)
    }
    #[implements("FR-621-AC-42")]
    #[doc(hidden)]
    pub fn from_recording_owner(original: RecordedRecordingAccounting) -> Self {
        Self {
            core: Ok(None),
            original_recording: Some(original),
            omit_partial_failure_err: false,
        }
    }

    /// Chosen only by the original partial acquisition-failure attachment.
    /// The actual Err remains owned; direct serialization still fails on it.
    #[implements("FR-621-AC-42", "FR-990-AC-20")]
    #[doc(hidden)]
    pub fn from_partial_recording_failure(original: RecordedRecordingAccounting) -> Self {
        Self {
            core: Ok(None),
            original_recording: Some(original),
            omit_partial_failure_err: true,
        }
    }

    #[implements("FR-621-AC-42")]
    #[doc(hidden)]
    pub fn from_original_recording(core: Result<ItemAccounting, AccountingError>) -> Self {
        Self {
            core: core.map(Some),
            original_recording: None,
            omit_partial_failure_err: false,
        }
    }

    #[doc(hidden)]
    pub fn is_empty(&self) -> bool {
        if let Some(original) = &self.original_recording {
            return self.omit_partial_failure_err && original.original().is_err();
        }
        matches!(&self.core, Ok(None))
    }

    #[implements("FR-286-AC-3")]
    #[doc(hidden)]
    pub fn from_identity(
        request_index: RequestIndex,
        settled_by: AccountingSettlement,
    ) -> Self {
        Self {
            core: ItemAccounting::new(request_index, settled_by).map(Some),
            original_recording: None,
            omit_partial_failure_err: false,
        }
    }

    #[doc(hidden)]
    pub fn empty() -> Self {
        Self {
            core: Ok(None),
            original_recording: None,
            omit_partial_failure_err: false,
        }
    }

    #[doc(hidden)]
    pub fn from_terminal<A>(record: &fsl_replay_base::proof_result::TerminalStorage<A>) -> Self {
        Self {
            core: ItemAccounting::from_terminal(record).map(Some),
            original_recording: None,
            omit_partial_failure_err: false,
        }
    }

    #[implements("FR-621-AC-37", "FR-226-AC-6", "FSpec-FR-331-AC-87")]
    #[doc(hidden)]
    pub fn from_admitted_terminal<A>(
        record: &fsl_replay_base::proof_result::TerminalStorage<A>,
        warning_storage: Option<filament_exact::StorageLease>,
    ) -> Self {
        Self {
            core: ItemAccounting::from_admitted_terminal(record, warning_storage).map(Some),
            original_recording: None,
            omit_partial_failure_err: false,
        }
    }

    #[doc(hidden)]
    pub fn from_graph(
        index: RequestIndex,
        record: &crate::model_check::graph_settle::StateGraphRecord,
    ) -> Self {
        let core = (|| {
            let mut core = ItemAccounting::new(index, AccountingSettlement::Result)?;
            let method = if record.method()
                == fsl_replay_base::model_check::state_graph::SYMBOLIC_POSSIBLE_METHOD
            {
                AccountingMethod::SymbolicPossible
            } else {
                AccountingMethod::Exploration
            };
            core.set_method(method, record.max_depth)?;
            core.set_sampling(record.seed, Some(record.witness_samples))?;
            for (limit, value) in record.limits {
                core.set_limit(limit.as_str(), value)?;
            }
            Ok(Some(core))
        })();
        Self {
            core,
            original_recording: None,
            omit_partial_failure_err: false,
        }
    }
}
