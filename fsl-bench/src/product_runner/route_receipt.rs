// SPDX-License-Identifier: AGPL-3.0-or-later
//! Read the Driver's passive Analyze route observation from stderr.

use super::{
    ProductExecutionClass, ProductOrderedDelivery, ProductOrderedProduct, ProductOrderedStorage,
};
use serde::Deserialize;
use serde_json::Value;
use std::collections::BTreeMap;

const FORMAT: &str = "fsl-analyze-route-observation/1";

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Sidecar {
    #[serde(rename = "format")]
    _format: String,
    #[serde(default, rename = "method")]
    _method: Option<String>,
    #[serde(default, rename = "storage")]
    _storage: Option<String>,
    #[serde(default, rename = "work")]
    _work: Option<serde_json::Value>,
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
    #[serde(default)]
    pub(super) ordered_discovery: Option<OrderedDiscoveryObservation>,
}

#[derive(Deserialize)]
#[serde(default, deny_unknown_fields)]
pub(super) struct OrderedDiscoveryObservation {
    pub(super) scalar_specialized: Option<bool>,
    pub(super) direct: Option<bool>,
    pub(super) staged: Option<bool>,
    pub(super) row_stride_bytes: Option<u64>,
    pub(super) row_bits: Option<u64>,
    pub(super) product: Option<ProductOrderedProduct>,
    pub(super) storage: Option<ProductOrderedStorage>,
    pub(super) workers: Option<u64>,
    pub(super) states: Option<u64>,
    pub(super) positions: Option<u64>,
    pub(super) transitions: Option<u64>,
}

impl Default for OrderedDiscoveryObservation {
    fn default() -> Self {
        Self {
            scalar_specialized: None,
            direct: None,
            staged: None,
            row_stride_bytes: None,
            row_bits: None,
            product: None,
            storage: None,
            workers: None,
            states: None,
            positions: None,
            transitions: None,
        }
    }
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
    let sidecar: Sidecar = serde_json::from_value(read_sidecar(stderr)?).ok()?;
    let mut routes = BTreeMap::new();
    let item_count = u64::try_from(item_count).ok()?;
    for observation in sidecar.observations {
        if observation.request_index >= item_count {
            return None;
        }
        if matches!(observation.stage, Stage::NativeReturned) {
            if observation.refused.is_none()
                || (observation.refused == Some(true)
                    && observation.ordered_discovery.is_some())
                || routes
                    .insert(observation.request_index, observation)
                    .is_some()
            {
                return None;
            }
        } else if observation.refused.is_some()
            || observation.execution_class.is_some()
            || observation.ordered_discovery.is_some()
        {
            return None;
        }
    }
    Some(routes)
}

pub(super) fn read_sidecar(stderr: &str) -> Option<Value> {
    read_unique_sidecar(stderr, FORMAT)
}

pub(super) fn read_unique_sidecar(stderr: &str, format: &str) -> Option<Value> {
    let mut sidecars = stderr.lines().filter_map(|line| {
        let value: Value = serde_json::from_str(line).ok()?;
        (value["format"] == format).then_some(value)
    });
    let receipt = sidecars.next()?;
    sidecars.next().is_none().then_some(receipt)
}
