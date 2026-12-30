// SPDX-License-Identifier: AGPL-3.0-or-later
//! Attach the strictly admitted package and its reader-backed descriptors.

use std::collections::{BTreeMap, HashMap};

use filament_semantic_value::location::ExpressionLocation;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::identity_text::WireLimits;
use fsl_foundation::runtime_value_path_wire::OccurrenceWire;
use fsl_package::AnalysisView;
use fsl_package_read::analysis_view::ValueFunction;
use fsl_package_read::input_preparation::InputPreparation;
use fsl_package_read::reader_protocol_projection::ReaderProtocolProjection;
use fsl_package_read::{BarePackage, BareWorld, CanonicalPackageBinding};
use ix_trace_rs::implements;

use crate::{CallGraph, CallKind, FunctionId, Terminator};

use super::operands::{self, Site};
use super::reader_lowering::locate_body;
use super::runtime::Authority;
use super::{ContentDigest, Projection, ProjectionError, RuntimePlan};

/// A function selected in the same authoritative read as its world and declaration.
pub struct ReaderInput<'a, 'p> {
    package: &'a BarePackage<'p>,
    world: &'a BareWorld,
    function: &'a ValueFunction,
    pub(super) declaration: &'a OccurrenceKey,
    bytes: &'a [u8],
}

impl<'a, 'p> ReaderInput<'a, 'p> {
    /// Pair the selected function and its world with the strict read that admitted the owner.
    pub fn new(
        binding: CanonicalPackageBinding<'a>,
        package: &'a BarePackage<'p>,
        world: &'a BareWorld,
        function: &'a ValueFunction,
        declaration: &'a OccurrenceKey,
    ) -> Result<Self, ProjectionError> {
        let bytes = binding.bytes_for(package).ok_or(ProjectionError::Binding)?;
        if package.value_function(&function.name).as_ref() != Some(function) {
            return Err(ProjectionError::Binding);
        }
        Ok(Self {
            package,
            world,
            function,
            declaration,
            bytes,
        })
    }

    /// The exact E5 artifact from the strict admission that owns this input.
    pub fn package_bytes(&self) -> &'a [u8] {
        self.bytes
    }

    /// The admitted package identity.
    pub fn package_name(&self) -> &str {
        self.package.package().name()
    }
}

impl ReaderInput<'_, '_> {
    pub(super) fn read(
        &self,
        preparation: &mut InputPreparation<'_>,
    ) -> Result<ReaderProtocolProjection, ProjectionError> {
        self.package
            .project_value_function_in_world(
                self.function,
                self.declaration,
                self.world,
                preparation,
            )
            .map_err(|failure| ProjectionError::Reader(Box::new(failure)))?
            .ok_or(ProjectionError::Binding)
    }
}

/// Run a generated function using its package-only authority.
///
/// The selected reader projection lives for the callback and is never
/// converted to a source graph or used to lower the body again.
#[implements("FR-1059-AC-9")]
pub fn with_reader_runtime<T>(
    projection: &Projection,
    input: ReaderInput<'_, '_>,
    preparation: &mut InputPreparation<'_>,
    limits: WireLimits<'_>,
    run: impl FnOnce(&RuntimePlan<'_>) -> T,
) -> Result<T, ProjectionError> {
    let bytes = input.package_bytes();
    let [entry] = projection.0.entries.as_slice() else {
        return Err(ProjectionError::Reference(
            "reader runtime expects one selected entry",
        ));
    };
    if ContentDigest::package(bytes).to_string() != projection.0.package_digest
        || entry.occurrence != OccurrenceWire::of(input.declaration, &limits)?
    {
        return Err(ProjectionError::Binding);
    }
    projection.check_embedded_function()?;
    let graph = input.read(preparation)?;
    let selected = graph.selected_function().ok_or(ProjectionError::Binding)?;
    let identity = projection.function_identity(entry.function, &limits)?;
    if identity.as_ref() != Some(selected.node) {
        return Err(ProjectionError::Binding);
    }
    let sites = ReaderSites::read(&graph, &limits)?;
    sites.verify_calls(projection, &graph, &limits)?;
    let runtime = RuntimePlan::bind_from(
        projection,
        Authority::Reader {
            world: input.world,
            selected,
        },
        limits,
        |operation, location| {
            operands::bind_at(operation, location, || {
                let unsupported = || ProjectionError::Unsupported {
                    construct: "checked descriptor authority",
                    location: Box::new(location.clone()),
                };
                let index = *sites.locations.get(location).ok_or_else(unsupported)?;
                let kind = graph.kind(index).ok_or_else(unsupported)?;
                let value_type = graph.value_type(index).ok_or_else(unsupported)?;
                Ok(Site::new(kind, value_type, |index| {
                    Some((graph.kind(*index)?, graph.value_type(*index)?))
                }))
            })
        },
    )?;
    Ok(run(&runtime))
}

struct ReaderSites<'a> {
    locations: BTreeMap<ExpressionLocation, usize>,
    functions: HashMap<&'a filament_exact::NodeKey, usize>,
    calls: CallGraph,
}

impl<'a> ReaderSites<'a> {
    fn read(
        graph: &'a ReaderProtocolProjection,
        limits: &WireLimits<'_>,
    ) -> Result<Self, ProjectionError> {
        let mut locations = BTreeMap::new();
        let mut functions = HashMap::new();
        let mut edges = HashMap::new();
        let mut pending = vec![graph
            .selected_function_index()
            .ok_or(ProjectionError::Binding)?];
        while let Some(function) = pending.pop() {
            limits.bounds.poll()?;
            if edges.contains_key(&function) {
                continue;
            }
            let callable = graph.function(function).ok_or(ProjectionError::Binding)?;
            let root = callable
                .body_location
                .or_else(|| graph.location(callable.body))
                .ok_or(ProjectionError::Reference("admitted function body owner"))?;
            if functions.insert(callable.node, function).is_some() {
                return Err(ProjectionError::Binding);
            }
            let calls = locate_body(graph, callable.body, root, &mut locations, limits)?;
            pending.extend(calls.iter().copied());
            edges.insert(function, calls);
        }
        let mut sites = BTreeMap::new();
        for (index, location) in locations {
            if sites.insert(location.clone(), index).is_some() {
                return Err(ProjectionError::Unsupported {
                    construct: "ambiguous checked expression location",
                    location: Box::new(location),
                });
            }
        }
        Ok(Self {
            locations: sites,
            functions,
            calls: CallGraph::new(&edges),
        })
    }

    fn verify_calls(
        &self,
        projection: &Projection,
        graph: &ReaderProtocolProjection,
        limits: &WireLimits<'_>,
    ) -> Result<(), ProjectionError> {
        let owners = (0..projection.functions().len())
            .map(|index| {
                let identity = projection.function_identity(FunctionId(index), limits)?;
                identity
                    .as_ref()
                    .and_then(|identity| self.functions.get(identity).copied())
                    .ok_or(ProjectionError::Binding)
            })
            .collect::<Result<Vec<_>, _>>()?;
        for (index, function) in projection.functions().iter().enumerate() {
            let caller = owners[index];
            let admitted = graph.function(caller).ok_or(ProjectionError::Binding)?;
            if admitted
                .body_location
                .or_else(|| graph.location(admitted.body))
                != Some(&function.location)
            {
                return Err(ProjectionError::Binding);
            }
            for block in &function.blocks {
                limits.bounds.poll()?;
                let Terminator::Call {
                    callee,
                    kind: CallKind::Native,
                    location,
                    ..
                } = &block.end
                else {
                    continue;
                };
                let target = owners[callee.0];
                let site = self
                    .locations
                    .get(location)
                    .and_then(|site| graph.kind(*site));
                if location.origin != function.location.origin
                    || !matches!(site, Some(filament_checked::node::NodeKind::Call { function, .. }) if *function == target)
                    || self.calls.kind(Some(caller), target) != CallKind::Native
                {
                    return Err(ProjectionError::Reference("unproven checked native call"));
                }
            }
        }
        Ok(())
    }
}
