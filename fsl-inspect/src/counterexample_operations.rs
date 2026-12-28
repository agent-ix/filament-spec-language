// SPDX-License-Identifier: AGPL-3.0-or-later
//! Authored parameter names for rendering positional counterexample arguments.

use std::{collections::BTreeMap, sync::Arc};

use fsl_package::CheckedPackage;

/// The checked operation signatures needed to name counterexample arguments.
#[derive(Clone, Debug, Default)]
pub struct CounterexampleOperations(Arc<BTreeMap<String, Option<Vec<String>>>>);

impl CounterexampleOperations {
    /// Retain operation parameter names in signature order from a checked package.
    pub fn from_checked_package(package: &CheckedPackage) -> Self {
        let checked = package.checked();
        let operations = checked.scope().operations();
        let mut signatures = BTreeMap::new();
        for (owner, effective) in checked.owner_types() {
            for operation in operations.declared_by(effective.clone()) {
                let identity = format!("{}/{}", owner.node, operation.name());
                let names = Some(
                    operation
                        .parameters()
                        .iter()
                        .map(|(name, _)| name.clone())
                        .collect(),
                );
                signatures
                    .entry(identity)
                    .and_modify(|prior| {
                        if *prior != names {
                            *prior = None;
                        }
                    })
                    .or_insert(names);
            }
        }
        Self(Arc::new(signatures))
    }

    pub(crate) fn parameters(&self, operation: &str, arity: usize) -> Option<&[String]> {
        self.0
            .get(operation)?
            .as_deref()
            .filter(|signature| signature.len() == arity)
    }

    /// Borrow the checked names for an operation in an authenticated private
    /// proof terminal. Ambiguous names are unavailable.
    #[doc(hidden)]
    pub fn checked_parameters(&self, operation: &str, arity: usize) -> Option<&[String]> {
        self.parameters(operation, arity)
    }

    /// Build the renderer data from validated private proof-terminal labels.
    #[doc(hidden)]
    pub fn from_private_signatures(signatures: Vec<(String, Vec<String>)>) -> Self {
        Self(Arc::new(
            signatures
                .into_iter()
                .map(|(operation, names)| (operation, Some(names)))
                .collect(),
        ))
    }
}
