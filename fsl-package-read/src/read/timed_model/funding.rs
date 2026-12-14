// SPDX-License-Identifier: AGPL-3.0-or-later
//! One short loan of the caller's native preparation context.

use super::*;
use crate::input_preparation::{InputPreparation, InputPreparationFailure, InputPreparationStop};
use filament_exact::Reservation;
use ix_trace_rs::implements;
use std::cell::RefCell;

/// A shape defect or the unchanged first preparation failure.
#[derive(Debug, thiserror::Error)]
pub enum TimedModelReadFailure {
    /// The admitted timed graph could not be projected.
    #[error(transparent)]
    Shape(#[from] TimedModelError),
    /// The original allowance or observing cancellation stopped the read.
    #[error(transparent)]
    Stopped(#[from] InputPreparationStop),
    /// The original canonical identity codec failed.
    #[error(transparent)]
    Preparation(#[from] InputPreparationFailure),
}

pub(super) struct Funding<'a, 'b> {
    preparation: RefCell<Option<&'a mut InputPreparation<'b>>>,
    failure: RefCell<Option<TimedModelReadFailure>>,
}

impl<'a, 'b> Funding<'a, 'b> {
    pub(super) fn new(preparation: &'a mut InputPreparation<'b>) -> Self {
        Self {
            preparation: RefCell::new(Some(preparation)),
            failure: RefCell::new(None),
        }
    }
    pub(super) fn unfunded() -> Self {
        Self {
            preparation: RefCell::new(None),
            failure: RefCell::new(None),
        }
    }
    pub(super) fn take_failure(&self) -> Option<TimedModelReadFailure> {
        self.failure.borrow_mut().take()
    }

    fn run<T>(
        &self,
        operation: impl FnOnce(&mut InputPreparation<'_>) -> Result<T, InputPreparationFailure>,
    ) -> Result<Option<T>, TimedModelError> {
        if self.failure.borrow().is_some() {
            return Err(TimedModelError::PreparationStopped);
        }
        let mut preparation = self.preparation.borrow_mut();
        let Some(preparation) = preparation.as_deref_mut() else {
            return Ok(None);
        };
        match operation(preparation) {
            Ok(value) => Ok(Some(value)),
            Err(failure) => {
                let failure = match preparation.first_stop() {
                    Some(stop) => TimedModelReadFailure::Stopped(stop),
                    None => match failure {
                        InputPreparationFailure::Stop(stop) => TimedModelReadFailure::Stopped(stop),
                        other => TimedModelReadFailure::Preparation(other),
                    },
                };
                *self.failure.borrow_mut() = Some(failure);
                Err(TimedModelError::PreparationStopped)
            }
        }
    }
    #[implements("FR-940-AC-39", "FR-940-AC-67")]
    pub(super) fn work(&self, units: u128) -> Result<(), TimedModelError> {
        self.run(|preparation| preparation.work(units).map_err(Into::into))
            .map(|_| ())
    }
    #[implements("FR-940-AC-39", "FR-940-AC-67")]
    pub(super) fn storage(&self, units: u128, bytes: usize) -> Result<(), TimedModelError> {
        self.run(|preparation| {
            preparation.storage(units, bytes as u128)?;
            preparation.reserve(bytes).map_err(|_| {
                preparation
                    .first_stop()
                    .expect("reservation retains its original stop")
            })?;
            Ok(())
        })
        .map(|_| ())
    }
    pub(super) fn temporary(&self, bytes: usize) -> Result<(), TimedModelError> {
        self.storage(1, bytes)
    }
    #[implements("FR-940-AC-39", "FR-940-AC-67")]
    pub(super) fn compare(
        &self,
        left: &CheckedNodeId,
        right: &CheckedNodeId,
    ) -> Result<std::cmp::Ordering, TimedModelError> {
        let result = self.run(|preparation| {
            fsl_package_base::wire_id::compare_node_ids_native(left, right, preparation)
                .map_err(Into::into)
        })?;
        Ok(result.unwrap_or_else(|| left.cmp(right)))
    }
    pub(super) fn text_equal(&self, left: &str, right: &str) -> Result<bool, TimedModelError> {
        self.work(1)?;
        if left.len() != right.len() {
            return Ok(false);
        }
        for (left, right) in left.bytes().zip(right.bytes()) {
            self.work(1)?;
            if left != right {
                return Ok(false);
            }
        }
        Ok(true)
    }
    #[implements("FR-940-AC-39", "FR-940-AC-67")]
    pub(super) fn copy_id(&self, id: &CheckedNodeId) -> Result<CheckedNodeId, TimedModelError> {
        self.storage(1, std::mem::size_of::<CheckedNodeId>())?;
        for _ in &id.path {
            self.work(1)?;
            self.storage(
                1,
                std::mem::size_of::<filament_contract_model::CheckedNodePathSegment>(),
            )?;
        }
        Ok(id.clone())
    }
    pub(super) fn copy_text(&self, text: &str) -> Result<String, TimedModelError> {
        self.work(text.len() as u128 + 1)?;
        self.storage(1, text.len())?;
        Ok(text.to_owned())
    }
    #[implements("FR-940-AC-39", "FR-940-AC-67")]
    pub(super) fn metadata(
        &self,
        node: &CheckedSemanticNodeV2,
    ) -> Result<TimedNodeMetadata, TimedModelError> {
        let node_id = self.copy_id(&node.node_id)?;
        let semantic_type = self.copy_id(&node.semantic_type)?;
        let schema_version = self.copy_text(&node.schema_version)?.into_boxed_str();
        let mut dependencies = Vec::new();
        for id in &node.dependencies {
            dependencies.push(self.copy_id(id)?);
        }
        let mut occurrences = Vec::new();
        for occurrence in &node.occurrences {
            self.work(1)?;
            self.storage(1, std::mem::size_of_val(occurrence))?;
            occurrences.push(occurrence.clone());
        }
        let recursion_group = node
            .recursion_group
            .as_deref()
            .map(|text| self.copy_text(text).map(String::into_boxed_str))
            .transpose()?;
        if let Some(declaration) = &node.declaration {
            for name in &declaration.qualified_name {
                self.work(name.len() as u128 + 1)?;
                self.storage(1, name.len())?;
            }
        }
        if let Some(owner) = &node.owner {
            let parts: [Option<&str>; 2] = match owner {
                CheckedNodeOwner::ModelRoot { identity } => [Some(identity), None],
                CheckedNodeOwner::Source {
                    authority,
                    identity,
                } => [Some(authority), Some(identity)],
                CheckedNodeOwner::Model { identity, node } => [Some(identity), Some(node)],
            };
            for part in parts.into_iter().flatten() {
                self.work(part.len() as u128 + 1)?;
                self.storage(1, part.len())?;
            }
        }
        Ok(TimedNodeMetadata {
            node_id,
            schema_version,
            semantic_type,
            dependencies,
            occurrences,
            recursion_group,
            declaration: node.declaration.clone(),
            owner: node.owner.clone(),
        })
    }
    pub(super) fn literal_types(
        &self,
        types: &TimedLiteralTypes,
    ) -> Result<TimedLiteralTypes, TimedModelError> {
        Ok(TimedLiteralTypes {
            text: self.copy_id(&types.text)?,
            integer: types
                .integer
                .as_ref()
                .map(|id| self.copy_id(id))
                .transpose()?,
        })
    }
}
