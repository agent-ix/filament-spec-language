// SPDX-License-Identifier: AGPL-3.0-or-later
//! Project authenticated P from an already admitted native place/v2 seed.

use filament_canonical::Node;
use filament_exact::{Bounds, Stop, StorageBudget};
use ix_trace_rs::implements;

use super::{
    allocation, hex_digit, unrepresentable, Admission, CodecReservation, DeclarationScope,
    IdentityError, PlaceIdentity,
};

/// The declaration-scope codec's error or the kernel stop of the caller's
/// bounds and storage during a population projection.
#[derive(Debug, thiserror::Error)]
pub enum PopulationProjectionError {
    /// The caller's bounds or storage stopped the projection: cancellation,
    /// the storage bound or the allocator.
    #[error("clock population projection stopped: {0:?}")]
    Stopped(Stop),
    /// The declaration-scope codec's malformed or resource evidence.
    #[error(transparent)]
    Identity(IdentityError),
}

impl From<Stop> for PopulationProjectionError {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

impl From<IdentityError> for PopulationProjectionError {
    /// A codec stop stays a stop.
    fn from(error: IdentityError) -> Self {
        match error {
            IdentityError::Stopped(stop) => Self::Stopped(stop),
            error => Self::Identity(error),
        }
    }
}

impl PlaceIdentity {
    /// Project the population from a genuine already-admitted native Clock
    /// seed, such as the same ModelSystem's admitted initial states. This
    /// operation does not authenticate a declaration or validate raw place
    /// transport; raw inputs still use the ordinary full decode/admission.
    /// It deliberately does not decode owner/template/selectors or re-encode
    /// the complete place. The caller resolves this explicit scope through its
    /// admitted declaration authority, never equal-reference membership.
    ///
    /// # Errors
    /// The kernel stop of the caller's bounds or storage, or the same
    /// declaration-scope codec's error for a malformed admitted seed.
    #[implements("FR-226-AC-13")]
    pub fn population_with(
        text: &str,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<DeclarationScope, PopulationProjectionError> {
        let admission = Admission::new(bounds, storage)?;
        project(text, &admission).map_err(|error| match error {
            PopulationProjectionError::Identity(error) => admission.cause(error).into(),
            stopped @ PopulationProjectionError::Stopped(_) => stopped,
        })
    }
}

#[implements("FR-226-AC-13")]
fn project(
    text: &str,
    admission: &Admission<'_>,
) -> Result<DeclarationScope, PopulationProjectionError> {
    admission.poll()?;
    let encoded = text
        .strip_prefix("place/v2/")
        .ok_or(IdentityError::Malformed)?;
    let mut end = 0_usize;
    loop {
        admission.poll()?;
        match encoded.as_bytes().get(end) {
            Some(b'/') => break,
            Some(_) => end = end.checked_add(1).ok_or_else(unrepresentable)?,
            None => return Err(IdentityError::Malformed.into()),
        }
    }
    let component = &encoded[..end];
    if component.is_empty() || !component.len().is_multiple_of(2) {
        return Err(IdentityError::Malformed.into());
    }
    let decoded = component.len() / 2;
    let mut bytes = Vec::new();
    admission.reserve_vec(&mut bytes, decoded)?;
    for pair in component.as_bytes().as_chunks::<2>().0 {
        admission.poll()?;
        bytes.push((hex_digit(pair[0])? << 4) | hex_digit(pair[1])?);
    }

    // A genuine admitted P is a flat Source(4)/Model(3) string array. The
    // exact reader's heap requests go through the same admission.
    let max_input = u64::try_from(decoded).map_err(|_| unrepresentable())?;
    let document = filament_canonical::read_exact_with_reservation(
        &bytes,
        max_input,
        &mut CodecReservation(admission),
    )
    .map_err(|error| match error {
        filament_canonical::ReadError::Allocation { requested } => {
            PopulationProjectionError::Stopped(allocation(requested))
        }
        original => IdentityError::Read(original).into(),
    })?;
    admission.poll()?;
    let root = document.root();
    let Node::Array(mut items) = root.node() else {
        return Err(IdentityError::Malformed.into());
    };
    let len = items.len();
    if !matches!(len, 3 | 4) {
        return Err(IdentityError::Malformed.into());
    }
    // Fixed capacity is the declaration grammar's arity, not a configurable
    // recursion/storage ceiling or a new JSON data model.
    let mut parts = [root; 4];
    for part in &mut parts[..len] {
        admission.poll()?;
        *part = items.next().ok_or(IdentityError::Malformed)?;
    }
    DeclarationScope::read_parts_with(&parts[..len], |text| {
        Ok(super::encoding::copy_text(text, admission)?)
    })
}

#[cfg(test)]
mod tests {
    use filament_exact::{CancelCause, PhysicalStop, StorageClass};
    use fsl_semantics_value::test_context::context;
    use ix_trace_rs::trace;

    use super::super::{Carrier, CarrierLeaf, PathEntry, PlaceTemplate};
    use super::*;

    fn model() -> DeclarationScope {
        DeclarationScope::Model {
            identity: "native-model".into(),
            declaration: "ix://native/Population".into(),
        }
    }
    fn place(population: DeclarationScope, owner: String) -> PlaceIdentity {
        PlaceIdentity {
            population,
            owner,
            template: PlaceTemplate {
                scope: model(),
                path: vec![PathEntry::Field {
                    declaring: model(),
                    member: "ix://native/type/clock".into(),
                    carrier: Carrier {
                        layers: Vec::new(),
                        leaf: CarrierLeaf::Clock,
                    },
                }],
            },
            indices: Vec::new(),
        }
    }

    /// Codec-only supplied-scope controls; actual Clock-seed declaration
    /// authentication belongs to the ModelSystem admission/consumer fixture.
    #[trace("FR-226-AC-13")]
    #[test]
    fn projects_exact_source_and_model_populations_through_the_shared_codec() {
        let source = DeclarationScope::Source {
            authority: "π authority".into(),
            identity: "original\"source".into(),
            declaration: "ix://native/original-population".into(),
        };
        for expected in [model(), source] {
            let encoded = place(expected.clone(), "holder".into())
                .encode(filament_canonical::Limits::new(65536))
                .expect("native wellformed place identity");
            let (bounds, storage) = context();
            assert_eq!(
                PlaceIdentity::population_with(&encoded, &bounds, &storage)
                    .expect("bounded population projection"),
                expected
            );
            assert_eq!(
                PlaceIdentity::decode(&encoded, filament_canonical::Limits::new(65536))
                    .expect("ordinary decoder unchanged")
                    .population,
                expected
            );
            assert_eq!(storage.live(), 0, "the projection's lease is released");
        }
    }

    /// A storage bound smaller than the long owner component still admits
    /// the projection: only the population component is decoded and held.
    #[trace("FR-226-AC-13")]
    #[test]
    fn population_projection_does_not_parse_or_allocate_the_other_components() {
        let (bounds, _) = context();
        for holder in ["h".to_owned(), "long-original-owner".repeat(1024)] {
            let encoded = place(model(), holder)
                .encode(filament_canonical::Limits::new(100_000))
                .expect("same admitted P with different owner component");
            let storage = StorageBudget::new(StorageClass::Builder, 4096);
            assert_eq!(
                PlaceIdentity::population_with(&encoded, &bounds, &storage)
                    .expect("P-only projection"),
                model()
            );
        }
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn storage_cancellation_and_malformed_native_seed_keep_distinct_causes() {
        let encoded = place(model(), "holder".into())
            .encode(filament_canonical::Limits::new(65536))
            .expect("native fixture");
        let (bounds, _) = context();
        let empty = StorageBudget::new(StorageClass::Builder, 0);
        assert!(matches!(
            PlaceIdentity::population_with(&encoded, &bounds, &empty),
            Err(PopulationProjectionError::Stopped(Stop::Physical(
                PhysicalStop::WorkspaceLimit { .. }
            )))
        ));
        let (cancelled, storage) = context();
        cancelled.cancel().cancel(CancelCause::Requested);
        assert!(matches!(
            PlaceIdentity::population_with(&encoded, &cancelled, &storage),
            Err(PopulationProjectionError::Stopped(Stop::Cancelled {
                cause: CancelCause::Requested
            }))
        ));
        let malformed = encoded.replacen("5b", "5B", 1);
        let (bounds, storage) = context();
        assert!(matches!(
            PlaceIdentity::population_with(&malformed, &bounds, &storage),
            Err(PopulationProjectionError::Identity(
                IdentityError::Malformed
            ))
        ));
    }
}
