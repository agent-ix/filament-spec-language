// SPDX-License-Identifier: AGPL-3.0-or-later
//! Retain one authenticated cause per unavailable dispatch function. Do not
//! raise it until evaluation actually enters this guard or body (QSL-4832).

use super::*;
use filament_canonical::{Reservation, ReservationDenied, ReservationRequest};
use filament_semantic_value::catalog::projection::{FieldFormatter, ProjectionFailure};
use filament_semantic_value::catalog::{CatalogCode, CatalogCoded};
use std::sync::Arc;

const FEATURE: &str = "filament.op.model.dispatch_call";

#[derive(Debug)]
struct Fields {
    package: String,
    node: String,
}

#[derive(Clone, Debug)]
pub(in crate::reader_protocol_projection) struct DispatchRefusal(Arc<Fields>);

impl CatalogCoded for DispatchRefusal {
    #[implements("FR-390-AC-41", "FR-940-AC-86")]
    fn catalog_code(&self) -> CatalogCode {
        CatalogCode::new("unknown_required_feature", "unsupported-feature")
    }

    #[implements("FR-096-AC-7")]
    fn catalog_fields(&self) -> Option<BTreeMap<&'static str, String>> {
        Some(BTreeMap::from([
            ("feature", FEATURE.to_owned()),
            ("package", self.0.package.clone()),
            ("node", self.0.node.clone()),
        ]))
    }

    #[implements("FR-096-AC-7", "FR-226-AC-13")]
    fn project_catalog_fields(
        &self,
        output: &mut FieldFormatter<'_>,
    ) -> Result<Option<()>, ProjectionFailure> {
        output.text("feature", FEATURE)?;
        output.text("package", &self.0.package)?;
        output.text("node", &self.0.node)?;
        Ok(Some(()))
    }
}

impl ReaderFunction {
    #[implements("FR-390-AC-41", "FR-940-AC-86", "FR-226-AC-13")]
    pub(super) fn retain_dispatch_refusal(
        &mut self,
        nodes: &[ReaderProjectedNode],
        package: &str,
        caller: Option<&dyn ReaderProvision>,
    ) -> Result<(), BuildError> {
        if let Some(caller) = caller {
            caller.work(1).map_err(|_| BuildError::Preparation)?;
        }
        if self.body_location.is_some() || self.dispatch_refusal.is_some() {
            return Ok(());
        }
        for position in walk_following_using(nodes, self.body, |node| node.body_walk_node, caller)?
        {
            if let Some(caller) = caller {
                caller.work(1).map_err(|_| BuildError::Preparation)?;
            }
            let projected = nodes
                .get(position)
                .ok_or_else(|| fault("reader-dispatch-body-is-retained"))?;
            if projected.terms().next().is_some() {
                let fields = match caller {
                    Some(caller) => {
                        caller
                            .storage(
                                std::mem::size_of::<Fields>() + 2 * std::mem::size_of::<usize>(),
                            )
                            .map_err(|_| BuildError::Preparation)?;
                        Fields {
                            package: caller.text(package).map_err(|_| BuildError::Preparation)?,
                            node: funded_key(&self.key, caller)?,
                        }
                    }
                    None => Fields {
                        package: package.to_owned(),
                        node: fsl_foundation::node_wire::node_key_to_text(&self.key)
                            .map_err(|_| fault("dispatch-function-key-is-canonical"))?,
                    },
                };
                self.dispatch_refusal = Some(DispatchRefusal(Arc::new(fields)));
                break;
            }
        }
        Ok(())
    }
}

struct Provision<'a>(&'a dyn ReaderProvision);

impl Reservation for Provision<'_> {
    #[implements("FR-226-AC-13")]
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.0
            .permit_allocation(bytes)
            .map_err(|_| ReservationDenied)
    }

    #[implements("FR-226-AC-13")]
    fn request(&mut self, request: ReservationRequest) -> Result<(), ReservationDenied> {
        match request {
            ReservationRequest::Work { units, .. } => self.0.work(units),
            ReservationRequest::Initialized { bytes, .. } => self.0.storage(bytes),
            ReservationRequest::Capacity { bytes } => self.0.permit_allocation(bytes),
            _ => return Ok(()),
        }
        .map_err(|_| ReservationDenied)
    }
}

struct Output<'a> {
    caller: &'a dyn ReaderProvision,
    bytes: Vec<u8>,
}

impl filament_canonical::Sink for Output<'_> {
    #[implements("FR-226-AC-13")]
    fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), filament_canonical::Error> {
        #[cfg(feature = "test-support")]
        retention::observe(bytes.len());
        self.caller
            .storage(bytes.len())
            .and_then(|()| {
                self.caller
                    .allocation(self.bytes.try_reserve_exact(bytes.len()))
            })
            .map_err(|_| filament_canonical::Error::ReservationDenied {
                requested: bytes.len(),
            })?;
        self.bytes.extend_from_slice(bytes);
        Ok(())
    }
}

#[cfg(feature = "test-support")]
mod retention {
    use super::ReaderProtocolProjection;
    use fsl_foundation::budget::DiagnosticBudget;
    use std::cell::RefCell;

    struct Probe {
        owner: DiagnosticBudget,
        first: Option<(u64, usize)>,
    }

    thread_local! {
        static PROBE: RefCell<Option<Probe>> = const { RefCell::new(None) };
    }

    pub(super) fn observe(bytes: usize) {
        PROBE.with_borrow_mut(|slot| {
            if let Some(probe) = slot.as_mut() {
                probe
                    .first
                    .get_or_insert((probe.owner.usage().retained_bytes, bytes));
            }
        });
    }

    impl ReaderProtocolProjection {
        /// Observe the first original key retention charge without changing
        /// the diagnostic owner, its requests or their admission order.
        #[doc(hidden)]
        pub fn dispatch_retention(owner: &DiagnosticBudget, run: impl FnOnce()) -> (u64, usize) {
            PROBE.set(Some(Probe {
                owner: owner.clone(),
                first: None,
            }));
            run();
            PROBE
                .take()
                .and_then(|probe| probe.first)
                .expect("dispatch key retained")
        }
    }
}

#[implements("FR-226-AC-13", "FR-096-AC-7")]
fn funded_key(key: &NodeKey, caller: &dyn ReaderProvision) -> Result<String, BuildError> {
    let mut output = Output {
        caller,
        bytes: Vec::new(),
    };
    let mut provision = Provision(caller);
    let mut writer = filament_canonical::Writer::with_reservation(
        &mut output,
        filament_canonical::Limits::new(u64::MAX),
        &mut provision,
    );
    fsl_foundation::node_identity::encode_node_key(key, &mut writer)
        .and_then(|()| writer.finish())
        .map_err(|error| match error {
            filament_canonical::Error::ReservationDenied { .. } => BuildError::Preparation,
            _ => fault("dispatch-function-key-is-canonical").into(),
        })?;
    String::from_utf8(output.bytes).map_err(|_| fault("dispatch-function-key-is-utf8").into())
}
