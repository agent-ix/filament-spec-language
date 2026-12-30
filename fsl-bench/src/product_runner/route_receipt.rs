// SPDX-License-Identifier: AGPL-3.0-or-later
//! Read the Driver's passive Analyze route observation from stderr.

use super::ProductExecutionClass;
use serde::Deserialize;
use serde_json::Value;
use std::collections::BTreeMap;

const FORMAT: &str = "fsl-analyze-route-observation/1";

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Sidecar {
    #[serde(rename = "format")]
    _format: String,
    observations: Vec<DriverObservation>,
}

#[derive(Deserialize)]
#[serde(rename_all = "snake_case")]
enum Stage {
    Attempted,
    Admitted,
    NativeEntry,
    NativeReturned,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct DriverObservation {
    request_index: u64,
    pub(super) backend: Option<String>,
    stage: Stage,
    refused: Option<bool>,
    execution_class: Option<ProductExecutionClass>,
}

impl DriverObservation {
    pub(super) fn execution_class(&self) -> Option<ProductExecutionClass> {
        (self.refused == Some(false))
            .then_some(self.execution_class)
            .flatten()
    }
}

/// Read one sidecar and index its terminal records by original request position.
pub(super) fn read_terminal_routes(
    stderr: &str,
    item_count: usize,
) -> Option<BTreeMap<u64, DriverObservation>> {
    let mut sidecars = stderr.lines().filter_map(|line| {
        let value: Value = serde_json::from_str(line).ok()?;
        (value["format"] == FORMAT).then_some(value)
    });
    let sidecar: Sidecar = serde_json::from_value(sidecars.next()?).ok()?;
    if sidecars.next().is_some() {
        return None;
    }
    let mut routes = BTreeMap::new();
    let item_count = u64::try_from(item_count).ok()?;
    for observation in sidecar.observations {
        if observation.request_index >= item_count {
            return None;
        }
        if matches!(observation.stage, Stage::NativeReturned) {
            if observation.refused.is_none()
                || routes
                    .insert(observation.request_index, observation)
                    .is_some()
            {
                return None;
            }
        } else if observation.refused.is_some() || observation.execution_class.is_some() {
            return None;
        }
    }
    Some(routes)
}
