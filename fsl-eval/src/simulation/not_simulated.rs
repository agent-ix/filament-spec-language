// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-101: the dispositions returned before any state is explored or
//! sampled.

use filament_exact::NodeKey;
use filament_exact::ValueType;
use filament_semantic_value::catalog::{CatalogCode, CatalogCoded};
use filament_semantic_value::declaration::TypeEnvironment;
use filament_semantic_value::selection::DefinitionRef;
use fsl_semantics::family::{classify_extent_at, ClaimExtent, ClassifyFailure, UnboundedDomains};

use crate::simulation::protocol::UnboundCapacity;
use fsl_foundation::diagnostic::EncodingRefusal;
use fsl_foundation::stop_record::{StopCause, StopRecord};
use ix_trace_rs::implements;

/// The type positions the requires-bound pre-check visits at most, for every
/// caller that classifies a subject's roots: the model check, the closure
/// certificate check and replay classify the same roots under this one
/// limit, so they agree on what is bounded.
pub const BOUND_POSITIONS: u64 = 1 << 20;

/// A generated data member whose clock-reference domain needs a selector bound.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct ClockReferenceDomain {
    /// The actual field or parameter type position.
    pub member: filament_semantic_value::bound::DomainKey,
    /// The checked clock-place template.
    pub clock: NodeKey,
    /// The unbounded collection step in the template's declared place path.
    pub slot: Vec<u32>,
}

/// Every unbounded domain a `requires-bound` request named, by key, with its
/// kind (ADR-014 §4).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RequiresBound {
    /// The request's generic unbounded type domains, if any. When absent,
    /// `clock_references` is nonempty and identifies the required bounds.
    pub domains: Option<UnboundedDomains>,
    /// FSpec FR-785: the capacity names a protocol subject's binding leaves
    /// unbound, reported with the domains; empty for any other subject.
    pub capacities: Vec<UnboundCapacity>,
    /// Clock-reference members and the declared selector domains they need.
    pub clock_references: Vec<ClockReferenceDomain>,
}

impl std::fmt::Display for RequiresBound {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str("the request has an unbounded domain and requires a proof bound")?;
        for site in &self.clock_references {
            write!(
                formatter,
                "; member {:?} references clock {:?} slot {:?}",
                site.member, site.clock, site.slot
            )?;
        }
        Ok(())
    }
}

/// FR-125-AC-13, AC-23: two member records of one universe key with different
/// types. It names the key and both types, as the admission refusal did.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ConflictingIdentity {
    /// The universe key of both records.
    pub key: String,
    /// The type node of the first record in canonical order.
    pub first_type: String,
    /// The type node of the conflicting record.
    pub second_type: String,
}

/// Why `explore_request` or `sample_request` returned before exploring or
/// sampling anything (FR-101).
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum NotSimulated {
    /// The request's extent is unbounded (ADR-014 §4). No `TransitionSystem`
    /// method was called.
    #[error("{0}")]
    RequiresBound(RequiresBound),
    /// FSpec FR-785: a protocol subject's capacity binding leaves these
    /// capacity names unbound, so the item requires a bound before any
    /// state is explored. No `TransitionSystem` method was called.
    #[error("the protocol subject leaves a symbolic capacity unbound and requires a bound")]
    UnboundCapacity(Vec<UnboundCapacity>),
    /// `classify_extent` stopped: a node-count stage limit or an internal
    /// fault. Neither `RequiresBound` nor an exploration.
    #[error("the request's extent could not be classified: {0:?}")]
    Extent(ClassifyFailure),
    /// A claim has an object key with conflicting types in its initial states.
    #[error("instance key {} has conflicting object identities", .0.key)]
    ConflictingIdentity(Box<ConflictingIdentity>),
    /// `sampler` names a generator other than
    /// `filament.simulation.sampler/v1`, the only one
    /// `sample_request` runs. Refused before any draw;
    /// `explore_request` never returns this.
    #[error("sampler {supplied:?} is not the filament.simulation.sampler/v1 generator")]
    GeneratorMismatch {
        /// The `DefinitionRef` the caller supplied.
        supplied: DefinitionRef,
    },
    /// `system.initial()` returned no state to sample from.
    /// `explore_request` never returns this.
    #[error("the system has no initial state to sample from")]
    EmptyInitial,
    /// Parallel exploration needs at least one requested worker.
    #[error("parallel exploration requires a positive worker count")]
    Workers,
    /// The supplied workspace cannot hold the admitted per-state job envelope.
    #[error(
        "parallel exploration needs {needed} staging bytes, but only {available} are available"
    )]
    ParallelWorkspace {
        /// Bytes physically backed by the caller's workspace.
        available: u64,
        /// Bytes needed for one complete job.
        needed: u64,
    },
    /// A protocol initial state could not settle.
    #[error(transparent)]
    ProtocolInitial(Box<crate::simulation::protocol::ProtocolRefusal>),
    /// A `TransitionSystem::Key` or `TransitionId` reached during the walk
    /// has no RFC 8785 encoding (FR-101-AC-11). Unlike the other variants,
    /// this can happen after some of the walk has already run: the engine
    /// stops at the first state or successor that fails to encode.
    #[error(transparent)]
    KeyEncoding(#[from] EncodingRefusal),
    /// The kernel stopped the request under the caller's bounds or storage
    /// before it was decided: a stop, never a verdict about the request.
    #[error("the request stopped: {0:?}")]
    Stopped(StopRecord),
    /// A physical or semantic kernel failure occurred while building a key.
    #[error("the request key operation failed outside a stop: {0:?}")]
    KernelFailure(crate::simulation::ExpansionFailure),
}

impl From<filament_exact::Stop> for NotSimulated {
    fn from(stop: filament_exact::Stop) -> Self {
        match crate::simulation::ExpansionFailure::from_stop(stop) {
            crate::simulation::ExpansionFailure::Stopped(stop) => Self::Stopped(stop),
            crate::simulation::ExpansionFailure::Allocation { requested_bytes } => {
                Self::KeyEncoding(EncodingRefusal::Allocation {
                    requested: requested_bytes,
                })
            }
            failure @ (crate::simulation::ExpansionFailure::Fault(_)
            | crate::simulation::ExpansionFailure::NativePredicateProvider(_)) => {
                Self::KernelFailure(failure)
            }
        }
    }
}

impl NotSimulated {
    /// Original native allocator bytes, when this refusal retains them.
    pub fn allocation_requested(&self) -> Option<usize> {
        match self {
            Self::KeyEncoding(EncodingRefusal::Allocation { requested }) => Some(*requested),
            Self::Extent(ClassifyFailure::Stopped(filament_exact::Stop::Physical(
                filament_exact::PhysicalStop::Allocation { requested_bytes },
            ))) => Some(*requested_bytes),
            _ => None,
        }
    }

    /// Preserve an initial constructor's actual typed refusal; a kernel stop
    /// stays the stop.
    pub(crate) fn initial(refusal: crate::simulation::protocol::ProtocolRefusal) -> Self {
        match refusal {
            crate::simulation::protocol::ProtocolRefusal::Stopped(stop) => {
                Self::native_construction(crate::simulation::ExpansionFailure::Stopped(stop))
            }
            crate::simulation::protocol::ProtocolRefusal::Encoding(
                EncodingRefusal::Allocation { requested },
            ) => Self::KeyEncoding(EncodingRefusal::Allocation { requested }),
            other => Self::ProtocolInitial(Box::new(other)),
        }
    }

    /// Preserve a failure of ordinary native domain construction. A kernel
    /// stop stays the stop and a physical allocation failure without one keeps
    /// its bytes; anything else is a no-quota reservation denial, an internal
    /// invariant failure.
    pub fn native_construction(stop: crate::simulation::ExpansionFailure) -> Self {
        match stop {
            crate::simulation::ExpansionFailure::Stopped(stop) => Self::Stopped(stop),
            crate::simulation::ExpansionFailure::Allocation { requested_bytes } => {
                Self::KeyEncoding(EncodingRefusal::Allocation {
                    requested: requested_bytes,
                })
            }
            crate::simulation::ExpansionFailure::Fault(_) => Self::Extent(ClassifyFailure::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "simulation",
                    "ordinary-native-reservation-never-denies",
                ),
            )),
            failure @ crate::simulation::ExpansionFailure::NativePredicateProvider(_) => {
                Self::KernelFailure(failure)
            }
        }
    }

    /// This cause's catalog code, when it has one (ADR-013 O-16/O-17).
    /// `RequiresBound` is `None`, not an invented code: ADR-014 §4 and
    /// FSpec FR-181 treat requires-bound as a negotiation disposition the
    /// caller answers with a bounded request, never a refusal, exactly as
    /// `fsl-route`'s own `Disposition::RequiresBound` carries no catalog
    /// code (`fsl-route/src/routing.rs:29-31`); a `CatalogCoded` impl is
    /// documented as always `Category::Refusal` (`fsl_foundation::
    /// filament_semantic_value::catalog::CatalogCoded`), which `RequiresBound` is not, so this is
    /// an inherent method, not that trait. `GeneratorMismatch`,
    /// `EmptyInitial` and `KeyEncoding` are each
    /// `invalid_runtime_input`/`invalid-value`: `EmptyInitial` and
    /// `KeyEncoding` are the malformed-runtime-request category ADR-014
    /// TR-2 gives, and `GeneratorMismatch` is FR-101's own reading of the
    /// same code. `Extent` delegates to whichever of `classify_extent`'s
    /// own two failure types stopped it -- `LimitExceeded`'s own
    /// `stage_limit_exceeded`/`<kind>-exceeded`, or `InternalFault`'s own
    /// `runtime_invariant`/`established-invariant-broken` -- rather than
    /// inventing a third code for `Extent` itself.
    #[implements("FR-101-AC-17", "FR-101-AC-25")]
    pub fn catalog_code(&self) -> Option<CatalogCode> {
        match self {
            Self::RequiresBound(_) | Self::UnboundCapacity(_) => None,
            Self::ProtocolInitial(refusal) => {
                Some(CatalogCode::new(refusal.code().as_str(), refusal.cause()))
            }
            Self::ConflictingIdentity(_) => Some(CatalogCode::new(
                "invalid_runtime_input",
                "conflicting-identity",
            )),
            Self::EmptyInitial
            | Self::Workers
            | Self::KeyEncoding(EncodingRefusal::NoEncoding(_))
            | Self::GeneratorMismatch { .. } => {
                Some(CatalogCode::new("invalid_runtime_input", "invalid-value"))
            }
            Self::KeyEncoding(EncodingRefusal::Allocation { .. }) => {
                Some(CatalogCode::new("resource_exhausted", "allocation-failed"))
            }
            Self::ParallelWorkspace { .. } => Some(CatalogCode::new(
                "resource_exhausted",
                "insufficient-next-charge",
            )),
            Self::Extent(ClassifyFailure::Limit(exceeded))
            | Self::KeyEncoding(EncodingRefusal::Limit(exceeded)) => Some(exceeded.catalog_code()),
            Self::Extent(ClassifyFailure::Fault(fault)) => Some(fault.catalog_code()),
            Self::Stopped(stop) => Some(match stop.cause {
                StopCause::ValueLimit
                | StopCause::StorageLimit
                | StopCause::SearchLimit
                | StopCause::LiveFrames
                | StopCause::InputLimit => {
                    CatalogCode::new("resource_exhausted", "insufficient-next-charge")
                }
                StopCause::Deadline | StopCause::Cancelled => {
                    CatalogCode::new("cancelled", "caller-cancelled")
                }
            }),
            Self::KernelFailure(failure) => Some(failure.catalog_code()),
            Self::Extent(ClassifyFailure::Stopped(stop)) => {
                Some(crate::simulation::ExpansionFailure::from_stop(stop.clone()).catalog_code())
            }
        }
    }

    /// The structured payload for [`Self::catalog_code`]'s cause, when one
    /// applies (ADR-013 O-17, FR-096). `Extent(ClassifyFailure::Limit(_))`
    /// delegates to `LimitExceeded`'s own fields (`kind`, `bound`,
    /// `actual`). Parallel workspace refusal reports `available` and
    /// `needed` bytes. `RequiresBound` carries no
    /// catalog code at all; `InternalFault` carries no catalog fields; and
    /// FR-096's key table has no row for `invalid-value` (the same shape
    /// `BoundRefusal::catalog_fields` uses at `fsl-route/src/
    /// request.rs:179`).
    #[implements("FR-101-AC-25")]
    pub fn catalog_fields(&self) -> Option<std::collections::BTreeMap<&'static str, String>> {
        match self {
            Self::ParallelWorkspace { available, needed } => {
                Some(std::collections::BTreeMap::from([
                    ("available", available.to_string()),
                    ("needed", needed.to_string()),
                ]))
            }
            Self::KernelFailure(crate::simulation::ExpansionFailure::Allocation {
                requested_bytes,
            }) => Some(std::collections::BTreeMap::from([(
                "requested",
                requested_bytes.to_string(),
            )])),
            Self::KeyEncoding(EncodingRefusal::Allocation { requested }) => Some(
                std::collections::BTreeMap::from([("requested", requested.to_string())]),
            ),
            Self::Extent(ClassifyFailure::Limit(exceeded))
            | Self::KeyEncoding(EncodingRefusal::Limit(exceeded)) => exceeded.catalog_fields(),
            Self::RequiresBound(_)
            | Self::UnboundCapacity(_)
            | Self::ConflictingIdentity(_)
            | Self::EmptyInitial
            | Self::Workers
            | Self::ProtocolInitial(_)
            | Self::KeyEncoding(EncodingRefusal::NoEncoding(_))
            | Self::Extent(ClassifyFailure::Fault(_))
            | Self::GeneratorMismatch { .. }
            | Self::Stopped(_)
            | Self::KernelFailure(
                crate::simulation::ExpansionFailure::Fault(_)
                | crate::simulation::ExpansionFailure::Stopped(_)
                | crate::simulation::ExpansionFailure::NativePredicateProvider(_),
            )
            | Self::Extent(ClassifyFailure::Stopped(_)) => None,
        }
    }
}

/// A requires-bound root: the node that carries it, the child-index path
/// below that node at which its type sits (empty for the node itself; FSpec
/// FR-331 gives a model member its own path), and its checked type.
pub trait Root {
    /// The carrying node.
    fn node(&self) -> &NodeKey;
    /// The base path of the root's type in the node.
    fn base(&self) -> &[u32];
    /// The root's checked type.
    fn value_type(&self) -> &ValueType;
}

impl Root for (NodeKey, &ValueType) {
    fn node(&self) -> &NodeKey {
        &self.0
    }
    fn base(&self) -> &[u32] {
        &[]
    }
    fn value_type(&self) -> &ValueType {
        self.1
    }
}

impl Root for (NodeKey, Vec<u32>, &ValueType) {
    fn node(&self) -> &NodeKey {
        &self.0
    }
    fn base(&self) -> &[u32] {
        &self.1
    }
    fn value_type(&self) -> &ValueType {
        self.2
    }
}

/// Classify `domains`' extent (ADR-014 §4) before any `TransitionSystem`
/// method is called, shared by `explore_request` and `sample_request`
/// (FR-101).
///
/// The walk is bounded by `bounds` and `storage`; a stop of it is the
/// request's stop.
pub(crate) fn check_requires_bound<R: Root>(
    domains: &[R],
    types: &TypeEnvironment,
    position_limit: u64,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<(), NotSimulated> {
    let rooted: Vec<(NodeKey, Vec<u32>, &ValueType)> = domains
        .iter()
        .map(|root| (root.node().clone(), root.base().to_vec(), root.value_type()))
        .collect();
    match classify_extent_at(&rooted, types, position_limit, bounds, storage) {
        Ok(ClaimExtent::Bounded) => Ok(()),
        Ok(ClaimExtent::Unbounded(domains)) => Err(NotSimulated::RequiresBound(RequiresBound {
            domains: Some(domains),
            capacities: Vec::new(),
            clock_references: Vec::new(),
        })),
        Err(failure) => Err(NotSimulated::Extent(failure)),
    }
}

#[cfg(test)]
mod tests {
    use filament_exact::{LimitKind, Needed, Stop};
    use ix_trace_rs::trace;

    use super::NotSimulated;
    use crate::simulation::ExpansionFailure;

    #[test]
    #[trace("FR-262-AC-14")]
    fn native_construction_keeps_a_kernel_stop_as_the_stop() {
        let kernel = Stop::ValueLimit {
            limit: LimitKind::LiveOccurrences,
            bound: 1,
            needed: Needed::Unrepresentable,
        };
        let stop = match ExpansionFailure::from_stop(kernel) {
            ExpansionFailure::Stopped(stop) => stop,
            other => panic!("expected a typed stop record, got {other:?}"),
        };
        let refusal = NotSimulated::native_construction(ExpansionFailure::Stopped(stop.clone()));
        assert_eq!(refusal, NotSimulated::Stopped(stop));
    }
}
