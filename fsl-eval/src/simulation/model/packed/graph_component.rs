// SPDX-License-Identifier: AGPL-3.0-or-later
//! Canonical population presence and relationship payload for a checked row.

use filament_checked::key::DeclarationKey;
use filament_exact::{Bounds, ObjectReference, StorageBudget, StorageLease};
use filament_semantic_value::relationship_extent::{
    RelationshipExtent, RelationshipInstance, RelationshipPositions,
};
use ix_trace_rs::implements;

use super::super::super::runtime_contract::{RowLayoutError, RowLayoutErrorCode as Code};

const VERSION: u8 = 1;
const LINK_BYTES: usize = 26;
const EXTENT_HEADER_BYTES: usize = 9;
type EncodedExtent = (u32, bool, u32, Vec<GraphLink>);

pub(in crate::simulation::model) struct GraphComponent<'a> {
    presence: &'a [u8],
    records: &'a [u8],
    count: u32,
    relationships: u32,
    references: u32,
}

pub(in crate::simulation::model) struct GraphExtent<'a> {
    pub(in crate::simulation::model) relationship: u32,
    pub(in crate::simulation::model) complete: bool,
    links: &'a [u8],
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::simulation::model) struct GraphLink {
    pub(in crate::simulation::model) source: u32,
    pub(in crate::simulation::model) target: u32,
    pub(in crate::simulation::model) positions: RelationshipPositions,
}

impl GraphLink {
    fn order(self) -> (u32, u32, Option<u64>, Option<u64>) {
        (
            self.source,
            self.target,
            self.positions.source,
            self.positions.target,
        )
    }

    fn read(bytes: &[u8]) -> Result<Self, RowLayoutError> {
        let mut input = bytes;
        Ok(Self {
            source: read_u32(&mut input)?,
            target: read_u32(&mut input)?,
            positions: RelationshipPositions {
                source: read_position(&mut input)?,
                target: read_position(&mut input)?,
            },
        })
    }

    fn write(self, output: &mut Vec<u8>) {
        output.extend(self.source.to_le_bytes());
        output.extend(self.target.to_le_bytes());
        for position in [self.positions.source, self.positions.target] {
            output.push(u8::from(position.is_some()));
            output.extend(position.unwrap_or(0).to_le_bytes());
        }
    }
}

impl<'a> GraphExtent<'a> {
    fn read(input: &mut &'a [u8]) -> Result<Self, RowLayoutError> {
        let relationship = read_u32(input)?;
        let complete = read_bool(input)?;
        let count = read_u32(input)? as usize;
        let bytes = count
            .checked_mul(LINK_BYTES)
            .ok_or_else(|| error(Code::InvalidLength))?;
        Ok(Self {
            relationship,
            complete,
            links: take(input, bytes)?,
        })
    }

    pub(in crate::simulation::model) fn instances(
        &self,
    ) -> impl ExactSizeIterator<Item = GraphLink> + '_ {
        self.links
            .chunks_exact(LINK_BYTES)
            .map(|bytes| GraphLink::read(bytes).expect("component read validated all links"))
    }
}

impl<'a> GraphComponent<'a> {
    #[implements("FR-1097-AC-7")]
    pub(super) fn read(
        bytes: &'a [u8],
        populations: u32,
        relationships: u32,
        references: u32,
        bounds: &Bounds,
    ) -> Result<Self, RowLayoutError> {
        bounds.poll().map_err(RowLayoutError::stopped)?;
        let mut input = bytes;
        if take(&mut input, 1)?[0] != VERSION {
            return Err(error(Code::InvalidSchema));
        }
        let presence = take(&mut input, populations as usize)?;
        for &listed in presence {
            bounds.poll().map_err(RowLayoutError::stopped)?;
            if listed > 1 {
                return Err(error(Code::NonCanonicalPadding));
            }
        }
        let count = read_u32(&mut input)?;
        let records = input;
        let mut prior = None;
        for _ in 0..count {
            bounds.poll().map_err(RowLayoutError::stopped)?;
            let extent = GraphExtent::read(&mut input)?;
            if extent.relationship >= relationships {
                return Err(error(Code::UnknownTarget));
            }
            if prior
                .replace(extent.relationship)
                .is_some_and(|id| id >= extent.relationship)
            {
                return Err(error(Code::InvalidSchema));
            }
            let mut previous = None;
            for bytes in extent.links.chunks_exact(LINK_BYTES) {
                bounds.poll().map_err(RowLayoutError::stopped)?;
                let link = GraphLink::read(bytes)?;
                if link.source >= references || link.target >= references {
                    return Err(error(Code::UnknownTarget));
                }
                let order = link.order();
                if previous.replace(order).is_some_and(|last| last > order) {
                    return Err(error(Code::InvalidSchema));
                }
            }
        }
        if !input.is_empty() {
            return Err(error(Code::InvalidLength));
        }
        Ok(Self {
            presence,
            records,
            count,
            relationships,
            references,
        })
    }

    pub(in crate::simulation::model) fn is_listed(
        &self,
        population: u32,
    ) -> Result<bool, RowLayoutError> {
        self.presence
            .get(population as usize)
            .map(|&listed| listed == 1)
            .ok_or_else(|| error(Code::UnknownTarget))
    }

    pub(in crate::simulation::model) fn extents(
        &self,
    ) -> impl Iterator<Item = GraphExtent<'a>> + '_ {
        let mut records = self.records;
        (0..self.count).map(move |_| {
            GraphExtent::read(&mut records).expect("component read validated all extents")
        })
    }

    pub(in crate::simulation::model) fn decoded_bytes(
        &self,
        relationships: &[DeclarationKey],
    ) -> Result<u64, RowLayoutError> {
        if relationships.len() != self.relationships as usize {
            return Err(error(Code::WrongSchema));
        }
        let base = array_bytes::<RelationshipExtent<DeclarationKey>>(self.count as usize)?;
        let bytes = self.extents().try_fold(base, |total, extent| {
            let key = &relationships[extent.relationship as usize];
            total
                .checked_add(key.package.len())
                .and_then(|n| n.checked_add(key.node.len()))
                .and_then(|n| {
                    n.checked_add(
                        array_bytes::<RelationshipInstance>(extent.links.len() / LINK_BYTES)
                            .ok()?,
                    )
                })
                .ok_or_else(|| error(Code::InvalidLength))
        })?;
        u64::try_from(bytes).map_err(|_| error(Code::InvalidLength))
    }

    pub(in crate::simulation::model) fn decode_extents(
        &self,
        relationships: &[DeclarationKey],
        references: &[ObjectReference],
        bounds: &Bounds,
    ) -> Result<Vec<RelationshipExtent<DeclarationKey>>, RowLayoutError> {
        if relationships.len() != self.relationships as usize
            || references.len() != self.references as usize
        {
            return Err(error(Code::WrongSchema));
        }
        bounds.poll().map_err(RowLayoutError::stopped)?;
        let mut extents = reserved(self.count as usize)?;
        for extent in self.extents() {
            bounds.poll().map_err(RowLayoutError::stopped)?;
            let mut instances = reserved(extent.links.len() / LINK_BYTES)?;
            for link in extent.instances() {
                bounds.poll().map_err(RowLayoutError::stopped)?;
                instances.push(RelationshipInstance {
                    source: references[link.source as usize].clone(),
                    target: references[link.target as usize].clone(),
                    positions: link.positions,
                });
            }
            let key = &relationships[extent.relationship as usize];
            extents.push(RelationshipExtent {
                relationship: DeclarationKey {
                    package: copy_text(&key.package)?,
                    node: copy_text(&key.node)?,
                },
                complete: extent.complete,
                instances,
            });
        }
        Ok(extents)
    }

    #[implements("FR-1097-AC-4", "FR-1097-AC-7", "FR-1097-AC-9")]
    pub(super) fn update(
        &self,
        created_populations: &[u32],
        removed_references: &[u32],
        bounds: &Bounds,
        builder: &StorageBudget,
        mut admit_output: impl FnMut(usize) -> Result<(), RowLayoutError>,
    ) -> Result<(Vec<u8>, StorageLease), RowLayoutError> {
        bounds.poll().map_err(RowLayoutError::stopped)?;
        for &reference in removed_references {
            bounds.poll().map_err(RowLayoutError::stopped)?;
            if reference >= self.references {
                return Err(error(Code::UnknownTarget));
            }
        }
        let capacity = total_bytes(self.presence.len(), self.records.len())?;
        admit_output(capacity)?;
        let lease = reserve_bytes(builder, capacity)?;
        let mut output = reserved(capacity)?;
        output.push(VERSION);
        output.extend(self.presence);
        for &population in created_populations {
            bounds.poll().map_err(RowLayoutError::stopped)?;
            if population as usize >= self.presence.len() {
                return Err(error(Code::UnknownTarget));
            }
            output[1 + population as usize] = 1;
        }
        output.extend(self.count.to_le_bytes());
        for extent in self.extents() {
            bounds.poll().map_err(RowLayoutError::stopped)?;
            output.extend(extent.relationship.to_le_bytes());
            output.push(u8::from(extent.complete));
            let at = output.len();
            output.extend(0_u32.to_le_bytes());
            let mut count = 0_u32;
            for link in extent.instances() {
                bounds.poll().map_err(RowLayoutError::stopped)?;
                if !removed_references.contains(&link.source)
                    && !removed_references.contains(&link.target)
                {
                    link.write(&mut output);
                    count += 1;
                }
            }
            output[at..at + 4].copy_from_slice(&count.to_le_bytes());
        }
        Ok((output, lease))
    }
}

#[implements("FR-1097-AC-4", "FR-1097-AC-7")]
pub(super) fn encode(
    present: impl ExactSizeIterator<Item = bool>,
    extents: &[RelationshipExtent<DeclarationKey>],
    relationship_ordinal: impl Fn(&DeclarationKey) -> Option<u32>,
    reference_ordinal: impl Fn(&ObjectReference) -> Option<u32>,
    bounds: &Bounds,
    builder: &StorageBudget,
    admit: &mut impl FnMut(usize, usize) -> Result<(), RowLayoutError>,
) -> Result<(Vec<u8>, StorageLease), RowLayoutError> {
    bounds.poll().map_err(RowLayoutError::stopped)?;
    let count = checked_count(extents.len())?;
    checked_count(present.len())?;
    let mut staged_bytes = array_bytes::<EncodedExtent>(extents.len())?;
    let mut wire_bytes = array_bytes::<[u8; EXTENT_HEADER_BYTES]>(extents.len())?;
    for extent in extents {
        bounds.poll().map_err(RowLayoutError::stopped)?;
        let links = extent.instances.len();
        checked_count(links)?;
        staged_bytes = sum_bytes(staged_bytes, array_bytes::<GraphLink>(links)?)?;
        wire_bytes = sum_bytes(wire_bytes, array_bytes::<[u8; LINK_BYTES]>(links)?)?;
    }
    let capacity = total_bytes(present.len(), wire_bytes)?;
    admit(capacity, staged_bytes)?;
    let _staged = reserve_bytes(builder, staged_bytes)?;
    let mut records = reserved(extents.len())?;
    for extent in extents {
        bounds.poll().map_err(RowLayoutError::stopped)?;
        let ordinal =
            relationship_ordinal(&extent.relationship).ok_or_else(|| error(Code::UnknownTarget))?;
        let count = checked_count(extent.instances.len())?;
        let mut links = reserved(extent.instances.len())?;
        for instance in &extent.instances {
            bounds.poll().map_err(RowLayoutError::stopped)?;
            links.push(GraphLink {
                source: reference_ordinal(&instance.source)
                    .ok_or_else(|| error(Code::UnknownTarget))?,
                target: reference_ordinal(&instance.target)
                    .ok_or_else(|| error(Code::UnknownTarget))?,
                positions: instance.positions,
            });
        }
        links.sort_unstable_by_key(|link| link.order());
        records.push((ordinal, extent.complete, count, links));
    }
    records.sort_unstable_by_key(|record| record.0);
    if records.windows(2).any(|pair| pair[0].0 == pair[1].0) {
        return Err(error(Code::DuplicateTarget));
    }
    let lease = reserve_bytes(builder, capacity)?;
    let mut output = reserved(capacity)?;
    output.push(VERSION);
    for listed in present {
        bounds.poll().map_err(RowLayoutError::stopped)?;
        output.push(u8::from(listed));
    }
    output.extend(count.to_le_bytes());
    for (ordinal, complete, count, links) in records {
        bounds.poll().map_err(RowLayoutError::stopped)?;
        output.extend(ordinal.to_le_bytes());
        output.push(u8::from(complete));
        output.extend(count.to_le_bytes());
        for link in links {
            bounds.poll().map_err(RowLayoutError::stopped)?;
            link.write(&mut output);
        }
    }
    Ok((output, lease))
}

fn error(code: Code) -> RowLayoutError {
    RowLayoutError::new(code)
}

fn total_bytes(populations: usize, records: usize) -> Result<usize, RowLayoutError> {
    5_usize
        .checked_add(populations)
        .and_then(|n| n.checked_add(records))
        .ok_or_else(|| error(Code::InvalidLength))
}

fn array_bytes<T>(count: usize) -> Result<usize, RowLayoutError> {
    count
        .checked_mul(std::mem::size_of::<T>())
        .ok_or_else(|| error(Code::InvalidLength))
}

fn sum_bytes(left: usize, right: usize) -> Result<usize, RowLayoutError> {
    left.checked_add(right)
        .ok_or_else(|| error(Code::InvalidLength))
}

pub(super) fn reserve_bytes(
    builder: &StorageBudget,
    bytes: usize,
) -> Result<StorageLease, RowLayoutError> {
    builder
        .reserve(u64::try_from(bytes).map_err(|_| error(Code::InvalidLength))?)
        .map_err(RowLayoutError::stopped)
}

fn checked_count(count: usize) -> Result<u32, RowLayoutError> {
    u32::try_from(count).map_err(|_| error(Code::InvalidLength))
}

fn reserved<T>(count: usize) -> Result<Vec<T>, RowLayoutError> {
    let mut values = Vec::new();
    values
        .try_reserve_exact(count)
        .map_err(|_| error(Code::Allocation))?;
    Ok(values)
}

fn copy_text(text: &str) -> Result<String, RowLayoutError> {
    let mut value = String::new();
    value
        .try_reserve_exact(text.len())
        .map_err(|_| error(Code::Allocation))?;
    value.push_str(text);
    Ok(value)
}

fn take<'a>(input: &mut &'a [u8], len: usize) -> Result<&'a [u8], RowLayoutError> {
    let (bytes, remaining) = input
        .split_at_checked(len)
        .ok_or_else(|| error(Code::InvalidLength))?;
    *input = remaining;
    Ok(bytes)
}

fn read_bool(input: &mut &[u8]) -> Result<bool, RowLayoutError> {
    match take(input, 1)?[0] {
        0 => Ok(false),
        1 => Ok(true),
        _ => Err(error(Code::NonCanonicalPadding)),
    }
}

fn read_u32(input: &mut &[u8]) -> Result<u32, RowLayoutError> {
    Ok(u32::from_le_bytes(
        take(input, 4)?.try_into().expect("four bytes"),
    ))
}

fn read_position(input: &mut &[u8]) -> Result<Option<u64>, RowLayoutError> {
    let present = read_bool(input)?;
    let value = u64::from_le_bytes(take(input, 8)?.try_into().expect("eight bytes"));
    if !present && value != 0 {
        return Err(error(Code::NonCanonicalPadding));
    }
    Ok(present.then_some(value))
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::{
        EffectiveId, NodeKey, ObjectId, OriginalDeclarationKey, PathSegment, PhysicalStop, Stop,
        StorageClass, UniverseId,
    };
    use fsl_foundation::native_execution_limits::{
        NativeExecutionBudget, NativeExecutionLimitsV1, ResidentUsage,
    };

    #[test]
    #[ix_trace_rs::trace("FR-1097-AC-4", "FR-1097-AC-7", "FR-1097-AC-9")]
    fn graph_component_builder_bounds_staging_and_update() {
        fn assert_builder_stop(error: RowLayoutError) {
            assert_eq!(error.code, Code::Stopped);
            assert!(matches!(
                error.stop,
                Some(Stop::Physical(PhysicalStop::WorkspaceLimit {
                    class: StorageClass::Builder,
                    ..
                }))
            ));
        }

        let (bounds, _) = crate::test_support::context();
        let extents = [RelationshipExtent {
            relationship: DeclarationKey {
                package: "packed-test".into(),
                node: "owns".into(),
            },
            complete: true,
            instances: Vec::new(),
        }];
        let encode_extent = |builder: &StorageBudget| {
            encode(
                [false].into_iter(),
                &extents,
                |_| Some(0),
                |_| None,
                &bounds,
                builder,
                &mut |_, _| Ok(()),
            )
        };
        let encoded_bytes = total_bytes(1, EXTENT_HEADER_BYTES).unwrap() as u64;
        let staging_bytes = std::mem::size_of::<EncodedExtent>() as u64;
        let short = StorageBudget::new(StorageClass::Builder, staging_bytes + encoded_bytes - 1);
        assert_builder_stop(encode_extent(&short).unwrap_err());
        assert_eq!(short.live(), 0);
        let exact = StorageBudget::new(StorageClass::Builder, staging_bytes + encoded_bytes);
        let (bytes, lease) = encode_extent(&exact).unwrap();
        assert_eq!(exact.live(), encoded_bytes);

        let component = GraphComponent::read(&bytes, 1, 1, 0, &bounds).unwrap();
        let denied = StorageBudget::new(StorageClass::Builder, encoded_bytes);
        let native = NativeExecutionBudget::new(NativeExecutionLimitsV1 {
            candidate_tile_bytes: encoded_bytes - 1,
            ..NativeExecutionLimitsV1::default()
        });
        let mut candidate = native.reserve(ResidentUsage::default()).unwrap();
        let mut admitted_bytes = None;
        let denied_update = component.update(&[0], &[], &bounds, &denied, |bytes| {
            assert_eq!(denied.live(), 0);
            admitted_bytes = Some(bytes);
            candidate
                .resize(ResidentUsage {
                    candidate_tile_bytes: bytes as u128,
                    ..ResidentUsage::default()
                })
                .map_err(|_| error(Code::Stopped))
        });
        assert_eq!(admitted_bytes, Some(encoded_bytes as usize));
        let Err(refusal) = denied_update else {
            panic!("candidate graph payload must be admitted before allocation");
        };
        assert_eq!(refusal.code, Code::Stopped);
        assert_eq!(denied.live(), 0);
        assert_eq!(
            candidate.available().candidate_tile_bytes,
            u128::from(encoded_bytes - 1)
        );

        let short_update = StorageBudget::new(StorageClass::Builder, encoded_bytes - 1);
        assert_builder_stop(
            component
                .update(&[0], &[], &bounds, &short_update, |_| Ok(()))
                .unwrap_err(),
        );
        assert_eq!(short_update.live(), 0);
        let exact_update = StorageBudget::new(StorageClass::Builder, encoded_bytes);
        let (edited, edited_lease) = component
            .update(&[0], &[], &bounds, &exact_update, |_| Ok(()))
            .unwrap();
        assert_eq!(exact_update.live(), encoded_bytes);
        assert!(GraphComponent::read(&edited, 1, 1, 0, &bounds)
            .unwrap()
            .is_listed(0)
            .unwrap());
        drop((edited, edited_lease, bytes, lease));
        assert_eq!(exact.live(), 0);
        assert_eq!(exact_update.live(), 0);
    }

    #[test]
    #[ix_trace_rs::trace("FR-1097-AC-7", "FR-1097-AC-9")]
    fn graph_component_canonicalizes_extents_and_keeps_whole_endpoint_positions() {
        let (bounds, storage) = crate::test_support::context();
        let universe = UniverseId::construct(
            NodeKey::construct(
                "row-test-package".to_owned(),
                vec![
                    PathSegment::Text("model".to_owned()),
                    PathSegment::Text("object_type".to_owned()),
                    PathSegment::Text("row-test-root".to_owned()),
                ],
                0,
                &bounds,
                &storage,
            )
            .unwrap(),
            &bounds,
            &storage,
        )
        .unwrap();
        let target = EffectiveId::construct(
            None,
            OriginalDeclarationKey::construct(
                "packed-test".into(),
                "object-type".into(),
                &bounds,
                &storage,
            )
            .unwrap(),
            &bounds,
            &storage,
        )
        .unwrap();
        let references = ["a", "b"].map(|key| {
            ObjectReference::construct(
                universe.clone(),
                target.clone(),
                ObjectId::construct(key.into(), &bounds, &storage).unwrap(),
            )
        });
        let declarations = ["follows", "owns"].map(|node| DeclarationKey {
            package: "packed-test".into(),
            node: node.into(),
        });
        let edge = |source: usize, target: usize, positions| RelationshipInstance {
            source: references[source].clone(),
            target: references[target].clone(),
            positions,
        };
        let extreme = RelationshipPositions {
            source: Some(u64::MAX),
            target: Some(0),
        };
        let plain = RelationshipPositions::default();
        let complete = RelationshipExtent {
            relationship: declarations[0].clone(),
            complete: true,
            instances: Vec::new(),
        };
        let incomplete = RelationshipExtent {
            relationship: declarations[1].clone(),
            complete: false,
            instances: vec![edge(1, 1, plain), edge(0, 1, extreme), edge(1, 0, plain)],
        };
        let builder = StorageBudget::new(StorageClass::Builder, u64::MAX);
        let pack = |extents: &[RelationshipExtent<DeclarationKey>]| {
            encode(
                [false, true].into_iter(),
                extents,
                |key| {
                    declarations
                        .iter()
                        .position(|entry| entry == key)
                        .map(|i| i as u32)
                },
                |reference| {
                    references
                        .iter()
                        .position(|entry| entry == reference)
                        .map(|i| i as u32)
                },
                &bounds,
                &builder,
                &mut |_, _| Ok(()),
            )
            .unwrap()
        };
        let (bytes, _payload) = pack(&[incomplete.clone(), complete.clone()]);
        let mut reordered = incomplete;
        reordered.instances.reverse();
        assert_eq!(bytes, pack(&[complete, reordered]).0);

        let component = GraphComponent::read(&bytes, 2, 2, 2, &bounds).unwrap();
        assert!(!component.is_listed(0).unwrap());
        assert!(component.is_listed(1).unwrap());
        let decoded = component
            .decode_extents(&declarations, &references, &bounds)
            .unwrap();
        assert!(decoded[0].complete && decoded[0].instances.is_empty());
        assert!(!decoded[1].complete);
        assert_eq!(decoded[1].instances[0].positions, extreme);
        assert_eq!(decoded[1].instances[1].positions, plain);

        let (edited, _edited_payload) = component
            .update(&[0], &[0], &bounds, &builder, |_| Ok(()))
            .unwrap();
        let component = GraphComponent::read(&edited, 2, 2, 2, &bounds).unwrap();
        assert!(component.is_listed(0).unwrap());
        let mut extents = component.extents();
        assert!(extents.next().unwrap().complete);
        let remaining = extents.next().unwrap();
        assert!(!remaining.complete);
        assert!(remaining.instances().eq([GraphLink {
            source: 1,
            target: 1,
            positions: plain
        }]));
    }
}
