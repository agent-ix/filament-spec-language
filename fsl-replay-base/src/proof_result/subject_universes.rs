// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared admission of universe selectors against original snapshot provisions.

use filament_checked::key::DeclarationKey;
use fsl_eval::simulation::model::PopulationUniverse;
use fsl_semantics::model::domain_package::{DomainPackage, DomainPackageRecord};
use fsl_semantics::model::observation::{DocumentProvision, DocumentRef};
use ix_trace_rs::implements;
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};

/// A closed, read-only view of admitted snapshot documents.
#[derive(Clone, Copy)]
pub struct SubjectDocuments<'a>(Documents<'a>);

#[derive(Clone, Copy)]
enum Documents<'a> {
    /// The original request provision.
    Provision(&'a DocumentProvision),
    /// The funded flat copy retained beside a terminal decision.
    Retained(&'a [(DocumentRef, Vec<u8>)]),
}

impl<'a> SubjectDocuments<'a> {
    /// Borrow the original request's admitted provision.
    pub fn from_provision(documents: &'a DocumentProvision) -> Self {
        Self(Documents::Provision(documents))
    }
    pub(crate) fn retained(documents: &'a [(DocumentRef, Vec<u8>)]) -> Self {
        Self(Documents::Retained(documents))
    }
    /// Read an original document without constructing a new provision.
    #[implements("FR-1030-AC-13")]
    pub fn get(&self, document: &DocumentRef) -> Option<&'a [u8]> {
        match self.0 {
            Documents::Provision(documents) => documents.get(document).map(Vec::as_slice),
            Documents::Retained(documents) => documents
                .iter()
                .find(|(key, _)| key == document)
                .map(|(_, bytes)| bytes.as_slice()),
        }
    }
}

/// The original explicit universe-selection admission refusal.
#[derive(Debug, thiserror::Error)]
pub enum UniverseSelectionRefusal {
    /// A selected entry has no provisioned snapshot of the required shape.
    #[error("universe entry {position} {entry:?} names no provisioned snapshot")]
    Unprovisioned {
        /// Position in the original explicit selection.
        position: usize,
        /// The selected snapshot without a provision.
        entry: DocumentRef,
    },
    /// A selected snapshot marks a population incomplete.
    #[error("population {population} of a universe snapshot is incomplete")]
    Incomplete {
        /// The population named by the incomplete snapshot.
        population: String,
    },
}

/// A bounded explicit-universe admission result.
#[derive(Debug, thiserror::Error)]
pub enum BoundedUniverseSelectionError {
    /// The caller's original route Stop.
    #[error("universe selection stopped: {0:?}")]
    Stopped(filament_exact::Stop),
    /// The first semantic selector refusal.
    #[error(transparent)]
    Refused(#[from] UniverseSelectionRefusal),
}

/// Admit every explicit selector before population binding can filter rows.
#[implements("FR-620-AC-10", "FR-1030-AC-13")]
pub fn check_universes(
    selections: impl IntoIterator<Item = DocumentRef>,
    documents: SubjectDocuments<'_>,
) -> Result<(), UniverseSelectionRefusal> {
    check_universes_inner(selections, documents, || Ok(())).map_err(|error| match error {
        BoundedUniverseSelectionError::Refused(refusal) => refusal,
        BoundedUniverseSelectionError::Stopped(_) => {
            unreachable!("the unbounded checker poll cannot stop")
        }
    })
}

/// Admit explicit universe selectors while polling the caller's route between
/// selectors and population records.
#[implements("FR-620-AC-10", "FR-1030-AC-13", "FR-1011-AC-2")]
pub fn check_universes_bounded(
    selections: impl IntoIterator<Item = DocumentRef>,
    documents: SubjectDocuments<'_>,
    bounds: &filament_exact::Bounds,
) -> Result<(), BoundedUniverseSelectionError> {
    check_universes_inner(selections, documents, || {
        bounds
            .poll()
            .map_err(BoundedUniverseSelectionError::Stopped)
    })
}

fn check_universes_inner(
    selections: impl IntoIterator<Item = DocumentRef>,
    documents: SubjectDocuments<'_>,
    mut poll: impl FnMut() -> Result<(), BoundedUniverseSelectionError>,
) -> Result<(), BoundedUniverseSelectionError> {
    for (position, entry) in selections.into_iter().enumerate() {
        poll()?;
        let read = snapshot(documents, &entry)
            .ok_or(UniverseSelectionRefusal::Unprovisioned { position, entry })?;
        for population in read.populations {
            poll()?;
            if !population.complete {
                return Err(UniverseSelectionRefusal::Incomplete {
                    population: population.population,
                }
                .into());
            }
        }
    }
    Ok(())
}
/// A scheme-less population matching more than one source declaration.
#[derive(Debug, thiserror::Error)]
#[error("source population {population} is ambiguous among {declarations:?}")]
pub struct AmbiguousUniversePopulation {
    /// The selected snapshot population name.
    population: String,
    /// Distinct declarations matching that name.
    declarations: Vec<DeclarationKey>,
}

impl AmbiguousUniversePopulation {
    /// Preserve the original ambiguity payload when an outer layer records it.
    pub fn into_parts(self) -> (String, Vec<DeclarationKey>) {
        (self.population, self.declarations)
    }
}

/// Resolve a scheme-less population only when its source declaration is unique.
#[implements("FR-480-AC-2")]
pub fn unique_source_population(
    population: &str,
    declarations: impl IntoIterator<Item = DeclarationKey>,
) -> Result<Option<DeclarationKey>, AmbiguousUniversePopulation> {
    let declarations: BTreeSet<_> = declarations.into_iter().collect();
    if declarations.len() > 1 {
        return Err(AmbiguousUniversePopulation {
            population: population.to_owned(),
            declarations: declarations.into_iter().collect(),
        });
    }
    Ok(declarations.into_iter().next())
}

/// Resolve universe document selectors using the original subject admission rule.
#[implements("FR-569-AC-9", "FR-480-AC-2", "FR-1030-AC-13")]
#[ix_trace_rs::string_edge]
pub fn bind_universes(
    selections: impl IntoIterator<Item = DocumentRef>,
    documents: SubjectDocuments<'_>,
    source_packages: &[DomainPackage],
) -> Result<Vec<PopulationUniverse>, AmbiguousUniversePopulation> {
    let mut universes: BTreeMap<DeclarationKey, (Vec<String>, BTreeSet<String>)> = BTreeMap::new();
    for read in selections
        .into_iter()
        .filter_map(|selection| snapshot(documents, &selection))
    {
        for population in read
            .populations
            .iter()
            .filter(|population| population.complete)
        {
            let name = &population.population;
            let source_declaration = if name.starts_with("ix://") {
                None
            } else {
                unique_source_population(
                    name,
                    source_packages
                        .iter()
                        .flat_map(|source| &source.records)
                        .filter_map(|record| match record {
                            DomainPackageRecord::Population(source)
                                if source.key.node.rsplit('/').next() == Some(name.as_str()) =>
                            {
                                Some(source.key.clone())
                            }
                            _ => None,
                        }),
                )?
            };
            let declaration = name
                .strip_prefix("ix://")
                .and_then(|identity| identity.rsplit_once('/'))
                .map(|(package, _)| DeclarationKey {
                    package: package.to_owned(),
                    node: name.clone(),
                })
                .or(source_declaration)
                .unwrap_or_else(|| DeclarationKey {
                    package: read.model.identity.clone(),
                    node: name.clone(),
                });
            let (keys, seen) = universes.entry(declaration).or_default();
            for object in &population.objects {
                if seen.insert(object.key.clone()) {
                    keys.push(object.key.clone());
                }
            }
        }
    }
    Ok(universes
        .into_iter()
        .map(|(population, (keys, _))| PopulationUniverse { population, keys })
        .collect())
}

#[implements("FR-569-AC-9", "FR-1030-AC-13")]
#[ix_trace_rs::string_edge]
fn snapshot(documents: SubjectDocuments<'_>, selection: &DocumentRef) -> Option<Snapshot> {
    documents
        .get(selection)
        .and_then(|bytes| serde_json::from_slice(bytes).ok())
}

#[derive(Deserialize)]
struct Snapshot {
    model: Model,
    #[serde(rename = "anchor")]
    _anchor: Anchor,
    #[serde(default)]
    populations: Vec<Population>,
}
#[derive(Deserialize)]
struct Anchor {
    #[serde(rename = "kind")]
    _kind: String,
}
#[derive(Deserialize)]
struct Model {
    identity: String,
}
#[derive(Deserialize)]
struct Population {
    population: String,
    complete: bool,
    #[serde(default)]
    objects: Vec<Object>,
}
#[derive(Deserialize)]
struct Object {
    key: String,
}
