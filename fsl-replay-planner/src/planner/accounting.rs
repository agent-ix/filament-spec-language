// SPDX-License-Identifier: AGPL-3.0-or-later
//! The original operation's cumulative accounting and stop handle.

use ix_trace_rs::implements;

use filament_contract_model::{NativeJoinChargeKind, NativeJoinLocus, NativeJoinLocusSource};
use filament_exact::{Cancel, CancelCause};
use fsl_eval::simulation::model::ReferenceBudget;

use super::RequestRefusal;

/// The original operation's cumulative accounting and cancellation context
/// for a bound settlement request.
#[derive(Clone, Debug)]
pub struct AccountingContext {
    pub(super) original: ReferenceBudget,
    pub(super) cancel: Cancel,
    pub(super) documents: Option<super::ag1::RetainedDocuments>,
}

impl AccountingContext {
    /// Retain the original operation's accounting ledger and cancellation handle.
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    pub fn new(original: &ReferenceBudget, cancel: &Cancel) -> Self {
        Self {
            original: original.clone(),
            cancel: cancel.clone(),
            documents: None,
        }
    }

    /// Bind the digests of the operation's retained snapshot and universe
    /// bytes, which a composition request's `documents` must match (FSpec
    /// FR-492 admission step 8).
    #[must_use]
    #[implements("FSpec-FR-492-AC-24")]
    pub fn with_documents(mut self, documents: super::ag1::RetainedDocuments) -> Self {
        self.documents = Some(documents);
        self
    }

    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    pub(super) fn poll(&self) -> Result<(), RequestRefusal> {
        if self.cancel.poll() {
            Err(RequestRefusal::Cancelled(
                self.cancel.cause().unwrap_or(CancelCause::Requested),
            ))
        } else {
            Ok(())
        }
    }

    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    pub(super) fn charge(
        &self,
        work: u128,
        storage: u128,
        form: &'static str,
    ) -> Result<(), RequestRefusal> {
        self.poll()?;
        let mut original = self
            .original
            .0
            .lock()
            .map_err(|_| RequestRefusal::BudgetPoisoned)?;
        self.poll()?;
        let locus = NativeJoinLocus {
            source: NativeJoinLocusSource::Package,
            form,
        };
        for (kind, amount) in [
            (NativeJoinChargeKind::Work, work),
            (NativeJoinChargeKind::Storage, storage),
        ] {
            if let Err(denied) = original.accounted_charge(kind, amount, locus) {
                let (configured_bound, consumed) = match denied.kind {
                    NativeJoinChargeKind::Work => (original.work_limit(), original.consumed().work),
                    NativeJoinChargeKind::Storage => {
                        (original.storage_limit(), original.consumed().storage)
                    }
                };
                return Err(RequestRefusal::Native {
                    denied,
                    locus: original.first_unpaid_locus(),
                    configured_bound,
                    attempted_total: u128::from(consumed).saturating_add(denied.amount),
                });
            }
        }
        Ok(())
    }

    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    pub(super) fn bytes(&self, bytes: &[u8], form: &'static str) -> Result<(), RequestRefusal> {
        for chunk in bytes.chunks(4096) {
            self.charge(chunk.len() as u128, chunk.len() as u128, form)?;
        }
        self.poll()
    }

    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    pub(super) fn json<T: serde::Serialize + ?Sized>(
        &self,
        value: &T,
        form: &'static str,
    ) -> Result<(), RequestRefusal> {
        struct Meter<'a> {
            context: &'a AccountingContext,
            form: &'static str,
            bytes: u64,
            failure: Option<RequestRefusal>,
        }
        impl std::io::Write for Meter<'_> {
            #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
            fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
                let result = (|| {
                    self.context
                        .charge(bytes.len() as u128, bytes.len() as u128, self.form)?;
                    self.bytes = self
                        .bytes
                        .saturating_add(u64::try_from(bytes.len()).unwrap_or(u64::MAX));
                    Ok(())
                })();
                if let Err(error) = result {
                    self.failure = Some(error);
                    return Err(std::io::Error::other("original planner allowance stopped"));
                }
                Ok(bytes.len())
            }
            fn flush(&mut self) -> std::io::Result<()> {
                Ok(())
            }
        }
        let mut meter = Meter {
            context: self,
            form,
            bytes: 0,
            failure: None,
        };
        serde_json::to_writer(&mut meter, value)
            .map_err(|_| meter.failure.unwrap_or(RequestRefusal::BudgetPoisoned))
    }
}

impl AccountingContext {
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    pub(super) fn graph_error(
        error: fsl_package_base::wire_id::WireGraphError,
        native: &filament_contract_model::NativeJoinBudget,
        pointer: &str,
        identity_limit: u64,
    ) -> RequestRefusal {
        use fsl_package_base::wire_id::{StructuralKeyMaterializationError, WireGraphError};
        match error {
            WireGraphError::Cancelled(cause) => RequestRefusal::Cancelled(cause),
            WireGraphError::IdentityLimit(_) => RequestRefusal::IdentityLimit {
                configured_bound: identity_limit,
            },
            WireGraphError::Materialization(StructuralKeyMaterializationError::Budget {
                denied,
                configured_bound,
                locus,
            }) => {
                let consumed = match denied.kind {
                    NativeJoinChargeKind::Work => native.consumed().work,
                    NativeJoinChargeKind::Storage => native.consumed().storage,
                };
                RequestRefusal::Native {
                    denied,
                    configured_bound,
                    locus,
                    attempted_total: u128::from(consumed).saturating_add(denied.amount),
                }
            }
            _ => super::Fault::invalid(pointer.to_owned()).into(),
        }
    }

    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    pub(super) fn graph(
        &self,
        bytes: &[u8],
    ) -> Result<fsl_package_base::wire_id::WireGraph, RequestRefusal> {
        self.poll()?;
        let mut native = self
            .original
            .0
            .lock()
            .map_err(|_| RequestRefusal::BudgetPoisoned)?;
        fsl_package_base::wire_id::WireGraph::read_package_bytes_accounted(
            bytes,
            &mut native,
            self.original.1,
            &self.cancel,
        )
        .map_err(|error| {
            Self::graph_error(error, &native, "/item/node", self.original.1.input_bytes)
        })
    }

    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    pub(super) fn structural_value(
        &self,
        graph: &fsl_package_base::wire_id::WireGraph,
        value: &serde_json::Value,
        pointer: &str,
    ) -> Result<serde_json::Value, RequestRefusal> {
        self.poll()?;
        let mut native = self
            .original
            .0
            .lock()
            .map_err(|_| RequestRefusal::BudgetPoisoned)?;
        graph
            .structural_value_accounted(value, &mut native, self.original.1, &self.cancel)
            .map_err(|error| {
                Self::graph_error(error, &native, pointer, self.original.1.input_bytes)
            })
    }
}

impl AccountingContext {
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    pub(super) fn component_key(
        &self,
        graph: &fsl_package_base::wire_id::WireGraph,
        package: Option<&str>,
        value: &serde_json::Value,
        assumptions: &[usize],
        pointer: &str,
    ) -> Result<serde_json::Value, RequestRefusal> {
        self.poll()?;
        let mut native = self
            .original
            .0
            .lock()
            .map_err(|_| RequestRefusal::BudgetPoisoned)?;
        fsl_package_base::wire_id::component_key_structural_accounted(
            graph,
            package,
            value,
            assumptions,
            &mut native,
            self.original.1,
            &self.cancel,
        )
        .map_err(|error| Self::graph_error(error, &native, pointer, self.original.1.input_bytes))
    }
}
