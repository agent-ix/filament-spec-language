// SPDX-License-Identifier: AGPL-3.0-or-later
//! Required final producer facts in the identities/3 carrier (FR-531).

use filament_contract_model::{
    CheckedNodeId, SelectedSourceRecordMemberRow, SelectedSourceRecordRow, SelectedSourceUnionRow,
    SelectedUnionClockPayloadRow, SelectedUnionMemberRow,
};
use filament_exact::{Presence, UnionMember};
use serde::{Deserialize, Serialize};

use super::{ClockCollectionLayerJson, IdentityFileRefusal, IdentityMember};
use crate::equality_file::{OriginalNodeKey, OriginalValueType};

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct SourceTupleJson {
    structural_node: CheckedNodeId,
    source_authority: String,
    source_identity: String,
    qualified_declaration: Vec<String>,
    type_handle: OriginalNodeKey,
    positions: Vec<TuplePositionJson>,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct TuplePositionJson {
    ordinal: u64,
    #[serde(deserialize_with = "required_optional")]
    type_node: Option<CheckedNodeId>,
    #[serde(deserialize_with = "required_optional")]
    value_type: Option<OriginalValueType>,
    #[serde(deserialize_with = "required_optional")]
    member_type: Option<String>,
    collections: Vec<ClockCollectionLayerJson>,
}

fn required_optional<'de, D, T>(deserializer: D) -> Result<Option<T>, D::Error>
where
    D: serde::Deserializer<'de>,
    T: Deserialize<'de>,
{
    Option::<T>::deserialize(deserializer)
}

impl SourceTupleJson {
    pub(super) fn of(
        row: &filament_contract_model::SelectedSourceTupleRow,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, IdentityFileRefusal> {
        let malformed = || IdentityFileRefusal::Malformed {
            member: IdentityMember::SourceTuples,
        };
        let original = || super::original(IdentityMember::SourceTuples);
        Ok(Self {
            structural_node: row.structural_node.clone(),
            source_authority: row.source_authority.to_string(),
            source_identity: row.source_identity.to_string(),
            qualified_declaration: row
                .qualified_declaration
                .iter()
                .map(ToString::to_string)
                .collect(),
            type_handle: OriginalNodeKey::of(&row.type_handle, bounds, storage).map_err(original())?,
            positions: row
                .positions
                .iter()
                .map(|position| {
                    Ok(TuplePositionJson {
                        ordinal: position.ordinal,
                        type_node: position.type_node.clone(),
                        value_type: position
                            .value_type
                            .as_ref()
                            .map(|value| OriginalValueType::of(value, bounds, storage))
                            .transpose()
                            .map_err(original())?,
                        member_type: position.member_type.as_deref().map(str::to_owned),
                        collections: position
                            .collections
                            .iter()
                            .map(ClockCollectionLayerJson::of)
                            .collect(),
                    })
                })
                .collect::<Result<_, IdentityFileRefusal>>()?,
        })
    }

    pub(super) fn row(
        self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<filament_contract_model::SelectedSourceTupleRow, IdentityFileRefusal> {
        let malformed = || IdentityFileRefusal::Malformed {
            member: IdentityMember::SourceTuples,
        };
        let original = || super::original(IdentityMember::SourceTuples);
        Ok(filament_contract_model::SelectedSourceTupleRow {
            structural_node: self.structural_node,
            source_authority: self.source_authority.into(),
            source_identity: self.source_identity.into(),
            qualified_declaration: self
                .qualified_declaration
                .into_iter()
                .map(Into::into)
                .collect(),
            type_handle: self.type_handle.key(bounds, storage).map_err(original())?,
            positions: self
                .positions
                .into_iter()
                .map(|position| {
                    if position.type_node.is_some() != position.value_type.is_some()
                        || position.type_node.is_some() == position.member_type.is_some()
                        || (position.type_node.is_some() && !position.collections.is_empty())
                    {
                        return Err(malformed());
                    }
                    Ok(filament_contract_model::SelectedTuplePositionRow {
                        ordinal: position.ordinal,
                        type_node: position.type_node,
                        value_type: position
                            .value_type
                            .map(|value| value.value(bounds, storage).map(std::sync::Arc::new))
                            .transpose()
                            .map_err(original())?,
                        member_type: position.member_type.map(Into::into),
                        collections: position
                            .collections
                            .into_iter()
                            .map(ClockCollectionLayerJson::layer)
                            .collect(),
                    })
                })
                .collect::<Result<_, IdentityFileRefusal>>()?,
        })
    }
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct SourceUnionJson {
    structural_node: CheckedNodeId,
    source_authority: String,
    source_identity: String,
    qualified_declaration: Vec<String>,
    type_handle: OriginalNodeKey,
    settled_key: OriginalNodeKey,
    members: Vec<SourceUnionMemberJson>,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct SourceUnionMemberJson {
    declaration: OriginalNodeKey,
    identifier: String,
    payload_nodes: Vec<CheckedNodeId>,
    payload: Vec<OriginalValueType>,
    #[serde(default)]
    clock_payload: Vec<UnionClockPayloadJson>,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct UnionClockPayloadJson {
    ordinal: u64,
    presence: PresenceJson,
    member_type: String,
    collections: Vec<ClockCollectionLayerJson>,
}

impl SourceUnionJson {
    pub(super) fn of(
        row: &SelectedSourceUnionRow,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, IdentityFileRefusal> {
        let malformed = || IdentityFileRefusal::Malformed {
            member: IdentityMember::SourceUnions,
        };
        let original = || super::original(IdentityMember::SourceUnions);
        Ok(Self {
            structural_node: row.structural_node.clone(),
            source_authority: row.source_authority.to_string(),
            source_identity: row.source_identity.to_string(),
            qualified_declaration: row
                .qualified_declaration
                .iter()
                .map(ToString::to_string)
                .collect(),
            type_handle: OriginalNodeKey::of(&row.type_handle, bounds, storage).map_err(original())?,
            settled_key: OriginalNodeKey::of(&row.settled_key, bounds, storage).map_err(original())?,
            members: row
                .members
                .iter()
                .map(|member| {
                    Ok(SourceUnionMemberJson {
                        declaration: OriginalNodeKey::of(member.member.declaration(), bounds, storage)
                            .map_err(original())?,
                        identifier: member.member.identifier().to_owned(),
                        payload_nodes: member.payload_nodes.clone(),
                        payload: member
                            .payload
                            .iter()
                            .map(|value| OriginalValueType::of(value, bounds, storage).map_err(original()))
                            .collect::<Result<_, _>>()?,
                        clock_payload: member
                            .clock_payload
                            .iter()
                            .map(|entry| UnionClockPayloadJson {
                                ordinal: entry.ordinal,
                                presence: PresenceJson::of(entry.presence),
                                member_type: entry.member_type.to_string(),
                                collections: entry
                                    .collections
                                    .iter()
                                    .map(ClockCollectionLayerJson::of)
                                    .collect(),
                            })
                            .collect(),
                    })
                })
                .collect::<Result<_, IdentityFileRefusal>>()?,
        })
    }

    pub(super) fn row(
        self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<SelectedSourceUnionRow, IdentityFileRefusal> {
        let malformed = || IdentityFileRefusal::Malformed {
            member: IdentityMember::SourceUnions,
        };
        let original = || super::original(IdentityMember::SourceUnions);
        Ok(SelectedSourceUnionRow {
            structural_node: self.structural_node,
            source_authority: self.source_authority.into(),
            source_identity: self.source_identity.into(),
            qualified_declaration: self
                .qualified_declaration
                .into_iter()
                .map(Into::into)
                .collect(),
            type_handle: self.type_handle.key(bounds, storage).map_err(original())?,
            settled_key: self.settled_key.key(bounds, storage).map_err(original())?,
            members: self
                .members
                .into_iter()
                .map(|member| {
                    Ok(SelectedUnionMemberRow {
                        member: super::admitted_name(
                            UnionMember::construct(
                                member.declaration.key(bounds, storage).map_err(original())?,
                                member.identifier,
                                bounds,
                                storage,
                            ),
                            IdentityMember::SourceUnions,
                        )?,
                        payload_nodes: member.payload_nodes,
                        payload: member
                            .payload
                            .into_iter()
                            .map(|value| value.value(bounds, storage).map_err(original()))
                            .collect::<Result<_, _>>()?,
                        clock_payload: member
                            .clock_payload
                            .into_iter()
                            .map(|entry| SelectedUnionClockPayloadRow {
                                ordinal: entry.ordinal,
                                presence: entry.presence.presence(),
                                member_type: entry.member_type.into(),
                                collections: entry
                                    .collections
                                    .into_iter()
                                    .map(ClockCollectionLayerJson::layer)
                                    .collect(),
                            })
                            .collect(),
                    })
                })
                .collect::<Result<_, IdentityFileRefusal>>()?,
        })
    }
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct SourceRecordJson {
    structural_node: CheckedNodeId,
    source_authority: String,
    source_identity: String,
    qualified_declaration: Vec<String>,
    record_key: OriginalNodeKey,
    members: Vec<SourceRecordMemberJson>,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct SourceRecordMemberJson {
    original_member_identity: String,
    admitted_name: String,
    presence: PresenceJson,
    type_node: Option<CheckedNodeId>,
    value_type: Option<OriginalValueType>,
    #[serde(default)]
    member_type: Option<String>,
    #[serde(default)]
    collections: Vec<ClockCollectionLayerJson>,
}

#[derive(Deserialize, Serialize)]
#[serde(rename_all = "snake_case")]
enum PresenceJson {
    Required,
    Optional,
}

impl PresenceJson {
    fn of(presence: Presence) -> Self {
        match presence {
            Presence::Required => Self::Required,
            Presence::Optional => Self::Optional,
        }
    }

    fn presence(self) -> Presence {
        match self {
            Self::Required => Presence::Required,
            Self::Optional => Presence::Optional,
        }
    }
}

impl SourceRecordJson {
    pub(super) fn of(
        row: &SelectedSourceRecordRow,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, IdentityFileRefusal> {
        let malformed = || IdentityFileRefusal::Malformed {
            member: IdentityMember::SourceRecords,
        };
        let original = || super::original(IdentityMember::SourceRecords);
        Ok(Self {
            structural_node: row.structural_node.clone(),
            source_authority: row.source_authority.to_string(),
            source_identity: row.source_identity.to_string(),
            qualified_declaration: row
                .qualified_declaration
                .iter()
                .map(ToString::to_string)
                .collect(),
            record_key: OriginalNodeKey::of(&row.record_key, bounds, storage).map_err(original())?,
            members: row
                .members
                .iter()
                .map(|member| {
                    Ok(SourceRecordMemberJson {
                        original_member_identity: member.original_member_identity.to_string(),
                        admitted_name: member.admitted_name.to_string(),
                        presence: match member.presence {
                            Presence::Required => PresenceJson::Required,
                            Presence::Optional => PresenceJson::Optional,
                        },
                        type_node: member.type_node.clone(),
                        value_type: member
                            .value_type
                            .as_ref()
                            .map(|value| OriginalValueType::of(value, bounds, storage))
                            .transpose()
                            .map_err(original())?,
                        member_type: member.member_type.as_deref().map(str::to_owned),
                        collections: member
                            .collections
                            .iter()
                            .map(ClockCollectionLayerJson::of)
                            .collect(),
                    })
                })
                .collect::<Result<_, IdentityFileRefusal>>()?,
        })
    }

    pub(super) fn row(
        self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<SelectedSourceRecordRow, IdentityFileRefusal> {
        let malformed = || IdentityFileRefusal::Malformed {
            member: IdentityMember::SourceRecords,
        };
        let original = || super::original(IdentityMember::SourceRecords);
        Ok(SelectedSourceRecordRow {
            structural_node: self.structural_node,
            source_authority: self.source_authority.into(),
            source_identity: self.source_identity.into(),
            qualified_declaration: self
                .qualified_declaration
                .into_iter()
                .map(Into::into)
                .collect(),
            record_key: self.record_key.key(bounds, storage).map_err(original())?,
            members: self
                .members
                .into_iter()
                .map(|member| {
                    // FR-531: exactly a data entry (both type members, no clock
                    // members) or exactly a clock entry (neither, a `member_type`).
                    let data = member.type_node.is_some()
                        && member.value_type.is_some()
                        && member.member_type.is_none()
                        && member.collections.is_empty();
                    let clock = member.type_node.is_none()
                        && member.value_type.is_none()
                        && member.member_type.is_some();
                    if !(data || clock) {
                        return Err(malformed());
                    }
                    Ok(SelectedSourceRecordMemberRow {
                        original_member_identity: member.original_member_identity.into(),
                        admitted_name: member.admitted_name.into(),
                        presence: match member.presence {
                            PresenceJson::Required => Presence::Required,
                            PresenceJson::Optional => Presence::Optional,
                        },
                        type_node: member.type_node,
                        value_type: member
                            .value_type
                            .map(|value| value.value(bounds, storage).map(std::sync::Arc::new))
                            .transpose()
                            .map_err(original())?,
                        member_type: member.member_type.map(Into::into),
                        collections: member
                            .collections
                            .into_iter()
                            .map(ClockCollectionLayerJson::layer)
                            .collect(),
                    })
                })
                .collect::<Result<_, IdentityFileRefusal>>()?,
        })
    }
}
