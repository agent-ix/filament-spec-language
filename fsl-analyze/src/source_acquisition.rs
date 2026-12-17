// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer acquisition of the original source closure for native replay.

use std::collections::BTreeMap;

use fsl_package::CheckedPackage;
use fsl_replay_base::request::DependencyEntryWire;
use fsl_replay_base::source_provision::SourceProvision;

/// Preserve acquisition rows and derive only the model-owned rows absent there.
pub(crate) fn acquire_clock_selections(
    package: &CheckedPackage,
    provision: &SourceProvision,
) -> Result<Vec<fsl_package::TemporalClockSelection>, Box<fsl_replay::spine::CompileRefusal>> {
    let mut selections = provision.temporal_selections().to_vec();
    for derived in fsl_replay::spine::request_model_selections(package)? {
        if !selections.iter().any(|held| {
            held.source == derived.source
                && held.declaration_span == derived.declaration_span
                && held.trace == derived.trace
        }) {
            selections.push(derived);
        }
    }
    Ok(selections)
}

/// Original dependency sources in identity order, each native package once.
pub(crate) fn dependency_wires(package: &CheckedPackage) -> Vec<DependencyEntryWire> {
    let mut pending = package.dependencies().iter().collect::<Vec<_>>();
    let mut dependencies = BTreeMap::new();
    while let Some((identity, package)) = pending.pop() {
        if dependencies.contains_key(identity) {
            continue;
        }
        dependencies.insert(
            identity.clone(),
            DependencyEntryWire {
                identity: identity.to_string(),
                sources: package
                    .checker_record()
                    .sources()
                    .into_iter()
                    .map(|source| (source.authority().to_owned(), source.identity().to_owned()))
                    .collect(),
                refinement_internals: None,
            },
        );
        pending.extend(package.dependencies().iter());
    }
    dependencies.into_values().collect()
}
