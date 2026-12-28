// SPDX-License-Identifier: AGPL-3.0-or-later
//! The operation entries of the existing source-object identity file.

use filament_contract_model::{
    CheckedNodeId, SelectedSourceObjectMember, SelectedSourceObjectOperation,
};
use fsl_package_base::SourceObjectOperationFacts;
use serde::{Deserialize, Serialize};

use super::ClockCollectionLayerJson;

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct SourceObjectOperationJson {
    pub(super) identity: String,
    pub(super) query: bool,
    clock_parameters: Vec<String>,
    parameters: Vec<SourceObjectParameterJson>,
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "present_source_operation_result"
    )]
    result: Option<Option<SourceObjectParameterJson>>,
}

fn present_source_operation_result<'de, D: serde::Deserializer<'de>>(
    deserializer: D,
) -> Result<Option<Option<SourceObjectParameterJson>>, D::Error> {
    Option::deserialize(deserializer).map(Some)
}

/// One member entry of an operation's parameters or result: a data entry has a
/// `type_node`, a clock entry a `member_type` and its collection layers.
#[derive(Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct SourceObjectParameterJson {
    name: String,
    optional: bool,
    type_node: Option<CheckedNodeId>,
    member_type: Option<String>,
    collections: Vec<ClockCollectionLayerJson>,
}

impl SourceObjectOperationJson {
    pub(super) fn of(
        held: &SelectedSourceObjectOperation,
        operation: &SourceObjectOperationFacts,
    ) -> Self {
        let (identity, query) =
            fsl_package_base::internal::source_object_operation_facts(operation);
        Self {
            identity: identity.to_string(),
            query,
            clock_parameters: held
                .clock_parameters
                .iter()
                .map(ToString::to_string)
                .collect(),
            parameters: held
                .parameters
                .iter()
                .map(SourceObjectParameterJson::of)
                .collect(),
            result: held
                .result
                .as_ref()
                .map(|result| result.as_ref().map(SourceObjectParameterJson::of)),
        }
    }

    pub(super) fn member(&self) -> SelectedSourceObjectOperation {
        SelectedSourceObjectOperation {
            identity: self.identity.as_str().into(),
            query: self.query,
            clock_parameters: self
                .clock_parameters
                .iter()
                .map(|name| name.as_str().into())
                .collect(),
            parameters: self
                .parameters
                .iter()
                .cloned()
                .map(SourceObjectParameterJson::member)
                .collect(),
            result: self
                .result
                .clone()
                .map(|result| result.map(SourceObjectParameterJson::member)),
        }
    }
}

impl SourceObjectParameterJson {
    fn of(member: &SelectedSourceObjectMember) -> Self {
        Self {
            name: member.name.to_string(),
            optional: member.optional,
            type_node: member.type_node.clone(),
            member_type: member.member_type.as_deref().map(str::to_owned),
            collections: member
                .collections
                .iter()
                .map(ClockCollectionLayerJson::of)
                .collect(),
        }
    }

    fn member(self) -> SelectedSourceObjectMember {
        SelectedSourceObjectMember {
            name: self.name.into(),
            optional: self.optional,
            type_node: self.type_node,
            member_type: self.member_type.map(Into::into),
            collections: self
                .collections
                .into_iter()
                .map(ClockCollectionLayerJson::layer)
                .collect(),
        }
    }
}
