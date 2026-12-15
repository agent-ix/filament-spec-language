// SPDX-License-Identifier: AGPL-3.0-or-later
//! The reader's original last-write-wins ID tables, with a paid native order.

use ix_trace_rs::implements;

use std::collections::BTreeMap;

use filament_contract_model::CheckedNodeId;

use super::caller::AdmissionStopped;
use super::map_funding::MapFunding;

/// Ordinary readers keep their original BTree contract. The caller-funded
/// route uses the same native ordering through the SDK's charged comparator;
/// no raw checked-ID Ord call can reach an unrecognised private scratch guard.
/// The leading owner is the reader's original dependency index, not identity.
pub(in crate::reader_protocol_projection) enum NodeMap<V> {
    Ordinary(BTreeMap<(usize, CheckedNodeId), V>),
    Caller(Vec<((usize, CheckedNodeId), V)>),
}

impl<V> NodeMap<V> {
    #[implements("FR-226-AC-13")]
    pub(in crate::reader_protocol_projection) fn new(caller: Option<MapFunding<'_>>) -> Self {
        if caller.is_some() {
            Self::Caller(Vec::new())
        } else {
            Self::Ordinary(BTreeMap::new())
        }
    }

    #[implements("FR-226-AC-13")]
    fn position(
        entries: &[((usize, CheckedNodeId), V)],
        owner: usize,
        id: &CheckedNodeId,
        caller: MapFunding<'_>,
    ) -> Result<Result<usize, usize>, AdmissionStopped> {
        let mut low = 0;
        let mut high = entries.len();
        while low < high {
            caller.work(1).map_err(|_| AdmissionStopped)?;
            let middle = low + (high - low) / 2;
            let ((found_owner, found_id), _) = &entries[middle];
            let order = match found_owner.cmp(&owner) {
                std::cmp::Ordering::Equal => {
                    caller.compare(found_id, id).map_err(|_| AdmissionStopped)?
                }
                other => other,
            };
            match order {
                std::cmp::Ordering::Equal => return Ok(Ok(middle)),
                std::cmp::Ordering::Less => low = middle + 1,
                std::cmp::Ordering::Greater => high = middle,
            }
        }
        Ok(Err(low))
    }

    #[implements("FR-226-AC-13")]
    pub(in crate::reader_protocol_projection) fn get(
        &self,
        owner: usize,
        id: &CheckedNodeId,
        caller: Option<MapFunding<'_>>,
    ) -> Result<Option<&V>, AdmissionStopped> {
        match self {
            Self::Ordinary(entries) => Ok(entries.get(&(owner, id.clone()))),
            Self::Caller(entries) => {
                let caller = caller.expect("the paid ID table borrows its original caller");
                Ok(match Self::position(entries, owner, id, caller)? {
                    Ok(position) => Some(&entries[position].1),
                    Err(_) => None,
                })
            }
        }
    }

    #[implements("FR-226-AC-13")]
    pub(in crate::reader_protocol_projection) fn get_mut(
        &mut self,
        owner: usize,
        id: &CheckedNodeId,
        caller: Option<MapFunding<'_>>,
    ) -> Result<Option<&mut V>, AdmissionStopped> {
        match self {
            Self::Ordinary(entries) => Ok(entries.get_mut(&(owner, id.clone()))),
            Self::Caller(entries) => {
                let caller = caller.expect("the paid native-ID table borrows its actual caller");
                Ok(match Self::position(entries, owner, id, caller)? {
                    Ok(at) => Some(&mut entries[at].1),
                    Err(_) => None,
                })
            }
        }
    }
    #[implements("FR-226-AC-13")]
    pub(in crate::reader_protocol_projection) fn into_entries(
        self,
    ) -> impl Iterator<Item = ((usize, CheckedNodeId), V)> {
        let (ordinary, caller) = match self {
            Self::Ordinary(values) => (Some(values.into_iter()), None),
            Self::Caller(values) => (None, Some(values.into_iter())),
        };
        ordinary
            .into_iter()
            .flatten()
            .chain(caller.into_iter().flatten())
    }
    #[implements("FR-226-AC-13")]
    pub(in crate::reader_protocol_projection) fn iter(
        &self,
    ) -> impl Iterator<Item = (usize, &CheckedNodeId, &V)> {
        let (ordinary, caller) = match self {
            Self::Ordinary(values) => (Some(values.iter()), None),
            Self::Caller(values) => (None, Some(values.iter())),
        };
        ordinary
            .into_iter()
            .flatten()
            .chain(
                caller
                    .into_iter()
                    .flatten()
                    .map(|(key, value)| (key, value)),
            )
            .map(|((owner, id), value)| (*owner, id, value))
    }

    /// The key's actual copy/move has already been admitted at its producer.
    /// Only the new table entry and its actual insertion work are owed here.
    #[implements("FR-226-AC-13")]
    pub(in crate::reader_protocol_projection) fn insert(
        &mut self,
        owner: usize,
        id: CheckedNodeId,
        value: V,
        caller: Option<MapFunding<'_>>,
    ) -> Result<(), AdmissionStopped> {
        match self {
            Self::Ordinary(entries) => {
                entries.insert((owner, id), value);
            }
            Self::Caller(entries) => {
                let caller = caller.expect("the paid ID table borrows its original caller");
                match Self::position(entries, owner, &id, caller)? {
                    Ok(position) => entries[position].1 = value,
                    Err(position) => {
                        caller
                            .work(entries.len() - position)
                            .map_err(|_| AdmissionStopped)?;
                        caller.table_room(entries).map_err(|_| AdmissionStopped)?;
                        entries.insert(position, ((owner, id), value));
                    }
                }
            }
        }
        Ok(())
    }
}

impl NodeMap<usize> {
    #[implements("FR-226-AC-13")]
    pub(in crate::reader_protocol_projection) fn max_slot(
        &self,
        caller: Option<MapFunding<'_>>,
    ) -> Result<Option<usize>, AdmissionStopped> {
        let mut maximum = None;
        match self {
            Self::Ordinary(entries) => {
                for value in entries.values() {
                    maximum = Some(maximum.map_or(*value, |old: usize| old.max(*value)));
                }
            }
            Self::Caller(entries) => {
                let caller = caller.expect("the paid ID table borrows its original caller");
                for (_, value) in entries {
                    caller.work(1).map_err(|_| AdmissionStopped)?;
                    maximum = Some(maximum.map_or(*value, |old: usize| old.max(*value)));
                }
            }
        }
        Ok(maximum)
    }

    #[implements("FR-226-AC-13")]
    pub(in crate::reader_protocol_projection) fn copy(
        &self,
        caller: Option<MapFunding<'_>>,
    ) -> Result<Self, AdmissionStopped> {
        match self {
            Self::Ordinary(entries) => Ok(Self::Ordinary(entries.clone())),
            Self::Caller(entries) => {
                let caller = caller.expect("the paid ID table borrows its original caller");
                let mut copied = Vec::new();
                for ((owner, id), value) in entries {
                    caller.work(1).map_err(|_| AdmissionStopped)?;
                    let id = caller.copy_id(id).map_err(|_| AdmissionStopped)?;
                    caller
                        .table_room(&mut copied)
                        .map_err(|_| AdmissionStopped)?;
                    copied.push(((*owner, id), *value));
                }
                Ok(Self::Caller(copied))
            }
        }
    }
}
