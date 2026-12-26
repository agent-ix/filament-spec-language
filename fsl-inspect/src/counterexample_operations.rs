// SPDX-License-Identifier: AGPL-3.0-or-later
//! Authored parameter names for rendering positional counterexample arguments.

use std::{collections::BTreeMap, sync::Arc};

use fsl_package::CheckedPackage;
use fsl_semantics::model::{domain_package::DomainPackageRecord, intake::member_identity_name};

/// The checked operation signatures needed to name counterexample arguments.
#[derive(Clone, Debug, Default)]
pub struct CounterexampleOperations(Arc<BTreeMap<String, Option<Vec<String>>>>);

impl CounterexampleOperations {
    /// Retain operation parameter names in signature order from a checked package.
    pub fn from_checked_package(package: &CheckedPackage) -> Self {
        let mut signatures = BTreeMap::new();
        for record in package
            .checker_record()
            .source_packages()
            .iter()
            .flat_map(|model| &model.records)
        {
            let DomainPackageRecord::OperationMember(operation) = record else {
                continue;
            };
            let names = operation
                .parameters
                .iter()
                .map(|parameter| {
                    member_identity_name(&operation.key.node, &parameter.key.node)
                        .map(str::to_owned)
                })
                .collect::<Option<Vec<_>>>();
            signatures
                .entry(operation.key.node.clone())
                .and_modify(|prior| {
                    if *prior != names {
                        *prior = None;
                    }
                })
                .or_insert(names);
        }
        Self(Arc::new(signatures))
    }

    pub(crate) fn parameters(&self, operation: &str, arity: usize) -> Option<&[String]> {
        self.0
            .get(operation)?
            .as_deref()
            .filter(|signature| signature.len() == arity)
    }
}
