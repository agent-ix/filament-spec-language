// SPDX-License-Identifier: AGPL-3.0-or-later
//! The original operation's storage owner and stop handle.
//!
//! Discrete planner work is not counted against the original operation: each
//! unit observes cancellation and the deadline instead. Bytes the planner
//! processes are leased from the original operation's live storage owner
//! before they are processed, and stay leased until the last clone of the
//! context is dropped, so the operation's storage bound covers them for the
//! life of the request.

use std::sync::{Arc, Mutex};

use ix_trace_rs::implements;

use filament_contract_model::{NativeJoinLocus, NativeJoinLocusSource};
use filament_exact::{Bounds, Needed, PhysicalStop, Stop, StorageBudget, StorageLease};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_package_base::wire_id::BoundedWireGraphError;

use super::RequestRefusal;

/// The original operation's storage owner and cancellation context for a
/// bound settlement request.
#[derive(Clone, Debug)]
pub struct AccountingContext {
    bounds: Bounds,
    storage: StorageBudget,
    identity_limits: IdentityLimits,
    pub(super) documents: Option<super::ag1::RetainedDocuments>,
    /// The bytes this request holds on the original storage owner.
    held: Arc<Mutex<Option<StorageLease>>>,
}

impl AccountingContext {
    pub(super) fn bounded_graph_error(
        error: BoundedWireGraphError,
        pointer: &str,
        identity_limit: u64,
    ) -> RequestRefusal {
        match error {
            BoundedWireGraphError::Stop(stop) => RequestRefusal::stopped(stop, None),
            BoundedWireGraphError::Graph(error) => {
                Self::graph_error(error, pointer, identity_limit)
            }
        }
    }

    /// Retain the original operation's storage owner and cancellation handle.
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    pub fn new(bounds: &Bounds, storage: &StorageBudget, identity_limits: IdentityLimits) -> Self {
        Self {
            bounds: bounds.clone(),
            storage: storage.clone(),
            identity_limits,
            documents: None,
            held: Arc::new(Mutex::new(None)),
        }
    }

    /// Borrow the original read limits and storage owner for a new planner
    /// admission, observing the operation's cancellation handle.
    pub(super) fn read_context(&self) -> (Bounds, fsl_foundation::exec::StorageOwner) {
        (
            self.bounds.clone(),
            fsl_foundation::exec::StorageOwner::new(self.storage.clone(), "storage.builder_bytes"),
        )
    }

    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    pub(super) fn poll(&self) -> Result<(), RequestRefusal> {
        self.bounds
            .poll()
            .map_err(|stop| RequestRefusal::stopped(stop, None))
    }

    /// One unit of planner work of `_work` steps that processes `storage`
    /// bytes: cancellation and the deadline are observed, and the bytes are
    /// leased from the original storage owner before the step.
    ///
    /// # Errors
    ///
    /// [`RequestRefusal::Cancelled`] for an observed cancellation and
    /// [`RequestRefusal::Stopped`] when the storage owner refuses the bytes.
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    pub(super) fn charge(
        &self,
        _work: u128,
        storage: u128,
        form: &'static str,
    ) -> Result<(), RequestRefusal> {
        self.poll()?;
        if storage > 0 {
            let locus = NativeJoinLocus {
                source: NativeJoinLocusSource::Package,
                form,
            };
            let stopped = |stop| RequestRefusal::stopped(stop, Some(locus));
            let bytes = u64::try_from(storage).map_err(|_| {
                stopped(Stop::Physical(PhysicalStop::Capacity {
                    requested: Needed::Unrepresentable,
                }))
            })?;
            let mut held = self
                .held
                .lock()
                .map_err(|_| RequestRefusal::BudgetPoisoned)?;
            match held.as_mut() {
                Some(lease) => {
                    let total = lease.bytes().checked_add(bytes).ok_or_else(|| {
                        stopped(Stop::Physical(PhysicalStop::Capacity {
                            requested: Needed::Unrepresentable,
                        }))
                    })?;
                    lease.resize(total).map_err(stopped)?;
                }
                None => *held = Some(self.storage.reserve(bytes).map_err(stopped)?),
            }
        }
        self.poll()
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
        struct BudgetedWriter<'a> {
            context: &'a AccountingContext,
            form: &'static str,
            failure: Option<RequestRefusal>,
        }
        impl std::io::Write for BudgetedWriter<'_> {
            #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
            fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
                if let Err(error) =
                    self.context
                        .charge(bytes.len() as u128, bytes.len() as u128, self.form)
                {
                    self.failure = Some(error);
                    return Err(std::io::Error::other("original planner allowance stopped"));
                }
                Ok(bytes.len())
            }
            fn flush(&mut self) -> std::io::Result<()> {
                Ok(())
            }
        }
        let mut meter = BudgetedWriter {
            context: self,
            form,
            failure: None,
        };
        serde_json::to_writer(&mut meter, value)
            .map_err(|_| meter.failure.unwrap_or(RequestRefusal::BudgetPoisoned))
    }
}

/// The fixed wire context of a read without an original operation.
pub(super) fn default_wire_context() -> (&'static Bounds, &'static StorageBudget, IdentityLimits) {
    let (bounds, storage) = fsl_replay_base::shared_wire::serde_context();
    (bounds, storage, IdentityLimits::default())
}

impl AccountingContext {
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    pub(super) fn graph_error(
        error: fsl_package_base::wire_id::WireGraphError,
        pointer: &str,
        identity_limit: u64,
    ) -> RequestRefusal {
        use fsl_package_base::wire_id::{
            StructuralKeyMaterializationError, WireGraphError, WireGraphPreparationError,
            WireIdError,
        };
        match error {
            WireGraphError::Cancelled(cause) => RequestRefusal::Cancelled(cause),
            WireGraphError::IdentityLimit(_) => RequestRefusal::IdentityLimit {
                configured_bound: identity_limit,
            },
            WireGraphError::Materialization(StructuralKeyMaterializationError::Stopped {
                stop,
                locus,
            }) => RequestRefusal::stopped(stop, Some(locus)),
            WireGraphError::Preparation(WireGraphPreparationError::Stopped(stop))
            | WireGraphError::Materialization(StructuralKeyMaterializationError::Wire(
                WireIdError::Stopped(stop),
            ))
            | WireGraphError::Id(WireIdError::Stopped(stop)) => RequestRefusal::stopped(stop, None),
            _ => super::Fault::invalid(pointer.to_owned()).into(),
        }
    }

    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    pub(super) fn graph(
        &self,
        bytes: &[u8],
    ) -> Result<fsl_package_base::wire_id::WireGraph, RequestRefusal> {
        self.poll()?;
        use fsl_package_base::wire_id::WireGraph;

        WireGraph::read_package_bytes_with_identity_bounds(
            bytes,
            self.identity_limits,
            &self.bounds,
            &self.storage,
        )
        .map_err(|error| {
            Self::bounded_graph_error(error, "/item/node", self.identity_limits.input_bytes)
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
        graph
            .structural_value_with_identity_bounds(
                value,
                self.identity_limits,
                &self.bounds,
                &self.storage,
            )
            .map_err(|error| {
                Self::bounded_graph_error(error, pointer, self.identity_limits.input_bytes)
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
        fsl_package_base::wire_id::component_key_structural_with_identity_bounds(
            graph,
            package,
            value,
            assumptions,
            self.identity_limits,
            &self.bounds,
            &self.storage,
        )
        .map_err(|error| {
            Self::bounded_graph_error(error, pointer, self.identity_limits.input_bytes)
        })
    }
}
