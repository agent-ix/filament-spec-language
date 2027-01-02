// SPDX-License-Identifier: AGPL-3.0-or-later
//! The I2 reader for admitted checked-package/v2 bytes (FSpec FR-322).
//!
//! Contract IR parses and validates the envelope, graph, lock, source map
//! and diagnostics. This layer checks the requested library name against the
//! admitted package name, projects its structural node identities into
//! `NodeKey`, and constructs the import view and package source map. It
//! returns staged refusals with IR's loci and the caller's exact limits.

use ix_trace_rs::implements;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use filament_contract_model::{
    read_checked_package_bounded, CheckedPackageDispatchResult, CheckedPackageEvidence,
    CheckedPackageIncomplete, CheckedPackageLimit, CheckedPackageRefusalCode, CheckedPackageV2,
    CheckedSemanticNodeV2, CheckedSourceMapEntry, CheckedSourceRef, CheckedSourceRegion,
};

use crate::wire_id::{WireGraph, WireIdError};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::node_table::{scoped, DebugTable, DebugWith, With};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::diagnostic::{Code, JsonPointer, LimitExceeded, Locus, StageFailure, Staged};
#[cfg(any(test, feature = "test-support"))]
use fsl_foundation::source::provenance::InvalidProvenance;
use fsl_foundation::source::provenance::{PackageSourceMap, RawSourceRef, SourceRegion};
use fsl_foundation::Setting;
use fsl_package_base::{ClosureProvision, EmittedPackage};
use fsl_semantics::library::{ImportView, LibraryName, LibraryPackage};
use fsl_semantics::model::intake::ModelPackageInput;

pub(crate) use fsl_package_base::V2ReadLimits;
pub(crate) use fsl_package_base::{SourceMapDefect, V2ReadRefusal};

use fsl_package_base::EmitRefusal;

mod clause_root;
mod hyper_root;
mod model_correspondence;
mod schedulability_root;
mod task_product_input;
pub use task_product_input::{TaskInputRefusal, TaskProductInputs};
mod state_graph_root;
#[cfg(any(test, feature = "test-support"))]
pub(crate) use crate::source_read::tests as test_support;
#[cfg(test)]
pub(crate) mod tests;
mod timed_model;

/// Packages admitted by prior I2 reads, keyed by their declared library name.
#[derive(Debug, Default)]
pub struct AdmittedPackages(BTreeMap<LibraryName, AdmittedLibrary>);

#[derive(Debug)]
struct AdmittedLibrary {
    package: Arc<CheckedPackageV2>,
    emission: Option<Arc<fsl_package_base::Emission>>,
}

impl AdmittedPackages {
    /// Share an already admitted package without re-reading or copying it.
    pub fn shared_package(&self, name: &LibraryName) -> Option<Arc<CheckedPackageV2>> {
        self.0.get(name).map(|library| Arc::clone(&library.package))
    }

    /// The package a prior read admitted at `name`.
    pub fn package(&self, name: &LibraryName) -> Option<&CheckedPackageV2> {
        self.0.get(name).map(|library| library.package.as_ref())
    }

    pub(crate) fn import_read(
        &self,
        name: &LibraryName,
    ) -> Option<(Arc<CheckedPackageV2>, &fsl_package_base::Emission)> {
        let library = self.0.get(name)?;
        Some((Arc::clone(&library.package), library.emission.as_deref()?))
    }
}

pub(crate) fn admitted_packages_from_map(
    packages: BTreeMap<LibraryName, Arc<CheckedPackageV2>>,
) -> AdmittedPackages {
    AdmittedPackages(
        packages
            .into_iter()
            .map(|(identity, package)| {
                (
                    identity,
                    AdmittedLibrary {
                        package,
                        emission: None,
                    },
                )
            })
            .collect(),
    )
}

/// Read an emitted package and its dependency closure through I2.
///
/// The artifact identity must occur in the admitted root source map. Dependency
/// emissions are read only after their own dependencies, with exact package
/// identities selected by each package lock. Every read uses the caller's
/// bounds and live storage owner.
#[implements("FR-640-AC-17")]
#[allow(
    clippy::too_many_arguments,
    reason = "The package binding, evidence and route resources are explicit."
)]
pub fn read_import_view(
    package: &EmittedPackage,
    artifact_identity: RawSourceRef,
    identity: LibraryName,
    domain_packages: &ModelPackageInput,
    admitted: &mut AdmittedPackages,
    limits: V2ReadLimits,
    closure: &ClosureProvision,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<ImportView, ImportViewRefusal> {
    let stopped = |stop| ImportViewRefusal::Read {
        package: identity.clone(),
        refusal: Box::new(stopped_stage_failure(stop)),
    };
    bounds.poll().map_err(stopped)?;
    let mut pending: Vec<(LibraryName, bool)> = package
        .identity()
        .lock
        .dependency_selections
        .iter()
        .rev()
        .map(|selection| {
            LibraryName::new(selection.identity.as_ref())
                .map(|identity| (identity, false))
                .map_err(|_| ImportViewRefusal::UnheldDependency {
                    identity: identity.clone(),
                })
        })
        .collect::<Result<_, _>>()?;

    // A provision can mix individually valid artifacts. No child lock has
    // been verified yet, so do not infer acyclicity from the supplied map.
    let mut active = BTreeSet::from([identity.clone()]);
    while let Some((dependency, expanded)) = pending.pop() {
        bounds.poll().map_err(stopped)?;
        if !expanded && active.contains(&dependency) {
            return Err(ImportViewRefusal::DependencyCycle {
                identity: dependency,
            });
        }
        if admitted.0.contains_key(&dependency) {
            continue;
        }
        let emission =
            closure
                .emissions()
                .get(&dependency)
                .ok_or_else(|| ImportViewRefusal::Emission {
                    package: dependency.clone(),
                    refusal: None,
                })?;
        if !expanded {
            active.insert(dependency.clone());
            pending.push((dependency.clone(), true));
            for selection in emission
                .package()
                .identity()
                .lock
                .dependency_selections
                .iter()
                .rev()
            {
                let child = LibraryName::new(selection.identity.as_ref()).map_err(|_| {
                    ImportViewRefusal::UnheldDependency {
                        identity: dependency.clone(),
                    }
                })?;
                if active.contains(&child) {
                    return Err(ImportViewRefusal::DependencyCycle { identity: child });
                }
                if !admitted.0.contains_key(&child) {
                    pending.push((child, false));
                }
            }
            continue;
        }
        if !emission.omitted().is_empty() {
            return Err(ImportViewRefusal::Emission {
                package: dependency,
                refusal: None,
            });
        }
        let mut evidence = emission.evidence().clone();
        add_domain_evidence(&mut evidence, domain_packages, dependency.clone())?;
        add_dependency_evidence(
            &mut evidence,
            &emission.package().identity().lock.dependency_selections,
            admitted,
            dependency.clone(),
        )?;
        let read = read_checked_package_v2_at(
            emission.package().bytes(),
            dependency.clone(),
            emission.artifact_identity().clone(),
            limits,
            &evidence,
            bounds,
            storage,
        )
        .map_err(|refusal| ImportViewRefusal::Read {
            package: dependency.clone(),
            refusal: Box::new(refusal),
        })?
        .into_value();
        if !source_map_has_identity(&read, emission.artifact_identity(), bounds, storage)? {
            return Err(ImportViewRefusal::ArtifactIdentity {
                package: dependency,
                identity: emission.artifact_identity().clone(),
            });
        }
        active.remove(&dependency);
        admitted.0.insert(
            dependency,
            AdmittedLibrary {
                package: Arc::clone(&read.admitted),
                emission: Some(Arc::clone(emission)),
            },
        );
    }

    // The checked producer carries extension definitions needed by admission;
    // the reader still derives wire rows from these bytes and supplies current
    // domain and dependency evidence below.
    let mut evidence = closure.root_evidence().clone();
    add_domain_evidence(&mut evidence, domain_packages, identity.clone())?;
    add_dependency_evidence(
        &mut evidence,
        &package.identity().lock.dependency_selections,
        admitted,
        identity.clone(),
    )?;
    for feature in &package.identity().lock.required_features {
        evidence.support_feature(feature.to_string());
    }
    let read = read_checked_package_v2_at(
        package.bytes(),
        identity.clone(),
        artifact_identity.clone(),
        limits,
        &evidence,
        bounds,
        storage,
    )
    .map_err(|refusal| ImportViewRefusal::Read {
        package: identity.clone(),
        refusal: Box::new(refusal),
    })?
    .into_value();
    if !source_map_has_identity(&read, &artifact_identity, bounds, storage)? {
        return Err(ImportViewRefusal::ArtifactIdentity {
            package: identity,
            identity: artifact_identity,
        });
    }
    let view = read.package;
    admitted.0.insert(
        identity,
        AdmittedLibrary {
            package: Arc::clone(&read.admitted),
            emission: closure.root_emission(package).cloned(),
        },
    );
    Ok(view)
}

fn add_domain_evidence(
    evidence: &mut CheckedPackageEvidence,
    domain_packages: &ModelPackageInput,
    package: LibraryName,
) -> Result<(), ImportViewRefusal> {
    for (identity, document) in domain_packages.iter() {
        evidence
            .insert_domain_package_document(identity.as_str(), document.to_json_bytes())
            .map_err(|conflict| ImportViewRefusal::Evidence {
                package: package.clone(),
                conflict,
            })?;
    }
    Ok(())
}

fn add_dependency_evidence(
    evidence: &mut CheckedPackageEvidence,
    selections: &[filament_contract_model::CheckedDependencySelection],
    admitted: &AdmittedPackages,
    package: LibraryName,
) -> Result<(), ImportViewRefusal> {
    for selection in selections {
        let identity = LibraryName::new(selection.identity.as_ref()).map_err(|_| {
            ImportViewRefusal::UnheldDependency {
                identity: package.clone(),
            }
        })?;
        let dependency = admitted.shared_package(&identity).ok_or_else(|| {
            ImportViewRefusal::UnheldDependency {
                identity: identity.clone(),
            }
        })?;
        evidence
            .insert_dependency_package(identity.as_str(), dependency)
            .map_err(|conflict| ImportViewRefusal::Evidence {
                package: identity,
                conflict,
            })?;
    }
    Ok(())
}

fn source_map_has_identity(
    read: &V2Read,
    expected: &RawSourceRef,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<bool, ImportViewRefusal> {
    let package = &*read.admitted;
    let graph = wire_graph(package, bounds, storage).map_err(|error| {
        ImportViewRefusal::Read {
            package: LibraryName::of_package(package),
            refusal: Box::new(match error {
                WireIdError::Stopped(stop) => stopped_stage_failure(stop),
                _ => StageFailure::Fault(InternalFault::new(
                    "I2",
                    "admitted-node-ids-rebuild-structural-keys",
                )),
            }),
        }
    })?;
    let found = graph.keys().iter().any(|node| {
        read.source_map
            .occurrences(node)
            .flat_map(|(_, regions)| regions.iter())
            .any(|region| region.source() == expected)
    });
    bounds.poll().map_err(|stop| ImportViewRefusal::Read {
        package: LibraryName::of_package(package),
        refusal: Box::new(stopped_stage_failure(stop)),
    })?;
    Ok(found)
}

pub use clause_root::ClauseRootUnresolved;

pub(crate) use hyper_root::{
    emitted_identity as emitted_hyper_identity, emitted_wrapper as emitted_hyper_wrapper,
    wrappers as hyper_wrappers,
};
pub use hyper_root::{hyper_roots, resolve_hyper_root, HyperRoot, HyperRootUnresolved};
pub use schedulability_root::{
    resolve_schedulability_root, schedulability_roots, SchedulabilityRoot,
};
pub(crate) use state_graph_root::emitted_identity as emitted_state_graph_identity;
pub use state_graph_root::{
    resolve_state_graph_root, state_graph_roots, StateGraphKind, StateGraphRoot,
};
pub use timed_model::{
    CheckedClockPlace, CheckedConstraintTarget, CheckedGuardFamily, CheckedGuardPart,
    CheckedGuardQuantifier, CheckedResetTarget, CheckedTimeSource, CheckedTimeSourceKind, ClockComparison,
    ClockConstraintNode, ClockGuardNode, ClockPathStep, ClockResetNode, ResolvedClockPathStep,
    TimeInvariantNode, TimedLiteralTypes, TimedModelError, TimedModelNodes, TimedModelReadFailure,
    TimedNodeMetadata, UrgencyNode,
};

pub(crate) fn project_clock_place(
    node: &CheckedSemanticNodeV2,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<CheckedClockPlace, TimedModelReadFailure> {
    CheckedClockPlace::project(node, bounds, storage)
}

pub(crate) fn direct_union_presence_path(
    node: &CheckedSemanticNodeV2,
) -> Result<Option<(String, String)>, TimedModelError> {
    CheckedClockPlace::direct_union_presence_path(node)
}

/// A test's view of one [`read_checked_package_v2`] outcome, T-4's
/// `Result` unpacked so a test matches every arm by pattern.
#[cfg(any(test, feature = "test-support"))]
#[derive(Debug, Eq, PartialEq)]
pub enum Read {
    /// The read admitted the bytes.
    Verified {
        /// See [`V2Read::package`].
        package: ImportView,
        /// See [`V2Read::source_map`].
        source_map: PackageSourceMap,
        /// See [`V2Read::effective_limits`].
        effective_limits: V2ReadLimits,
        /// The complete IR-admitted graph retained by the reader.
        admitted: Arc<CheckedPackageV2>,
        /// Typed timed-model projections reconstructed from the admitted graph.
        timed_models: Vec<TimedModelNodes>,
    },
    /// `StageFailure::Refused`.
    Refused(V2ReadRefusal),
    /// `StageFailure::Limit`.
    Limit(LimitExceeded),
    /// `StageFailure::Cancelled`.
    Cancelled(filament_exact::CancelCause),
    /// `StageFailure::Stopped`.
    Stopped(filament_exact::Stop),
    /// `StageFailure::Fault`.
    Fault(filament_semantic_value::catalog::InternalFault),
}

/// [`read_checked_package_v2`], viewed as a [`Read`].
#[cfg(any(test, feature = "test-support"))]
pub fn read_v2(
    bytes: &[u8],
    identity: LibraryName,
    limits: V2ReadLimits,
    evidence: &CheckedPackageEvidence,
) -> Read {
    match read_checked_package_v2(bytes, identity, limits, evidence) {
        Ok(staged) => {
            let V2Read {
                package,
                source_map,
                effective_limits,
                admitted,
                timed_models,
            } = staged.into_value();
            Read::Verified {
                package,
                source_map: Arc::unwrap_or_clone(source_map),
                effective_limits,
                admitted,
                timed_models,
            }
        }
        Err(StageFailure::Refused(refusal)) => Read::Refused(refusal),
        Err(StageFailure::RefusedWithPayload(refusal, _)) => Read::Refused(*refusal),
        Err(StageFailure::Limit(limit)) => Read::Limit(limit),
        Err(StageFailure::LimitWithPayload(limit, _)) => Read::Limit(limit),
        Err(StageFailure::Cancelled(cause)) => Read::Cancelled(cause),
        Err(StageFailure::Stopped(stop)) => Read::Stopped(stop),
        Err(StageFailure::Fault(fault)) => Read::Fault(fault),
    }
}

/// A structural-key result split into the caller's stop (outer) and any
/// other key failure, which is `refused` (inner).
pub(crate) fn unless_stopped<T, E>(
    result: Result<T, WireIdError>,
    refused: impl FnOnce() -> E,
) -> Result<Result<T, E>, filament_exact::Stop> {
    match result {
        Ok(value) => Ok(Ok(value)),
        Err(WireIdError::Stopped(stop)) => Err(stop),
        Err(_) => Ok(Err(refused())),
    }
}

/// The stage failure of a stopped strict read, retaining the kernel stop.
pub(crate) fn stopped_stage_failure<P>(
    stop: filament_exact::Stop,
) -> StageFailure<fsl_package_base::V2ReadRefusal, P> {
    StageFailure::Stopped(stop)
}

pub(crate) fn raw_source_ref(source: &CheckedSourceRef) -> Result<RawSourceRef, SourceMapDefect> {
    Ok(RawSourceRef::new(&*source.authority, &*source.identity)?)
}

pub(crate) fn source_region(region: &CheckedSourceRegion) -> Result<SourceRegion, SourceMapDefect> {
    Ok(SourceRegion::new(
        raw_source_ref(&region.source)?,
        region.start,
        region.end,
    )?)
}

fn occurrence<'a>(
    graph: &WireGraph,
    entry: &'a CheckedSourceMapEntry,
    labels: &mut fsl_package_base::internal::source::SourceTextIndex<'a>,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Result<(OccurrenceKey, Vec<SourceRegion>), SourceMapDefect>, filament_exact::Stop> {
    let node = match unless_stopped(graph.key(&entry.node_id, bounds, storage), || {
        fsl_package_base::SourceMapDefect::NodeId
    })? {
        Ok(node) => node,
        Err(defect) => return Ok(Err(defect)),
    };
    let origin = crate::exact::origin(entry.role.as_wire(), entry.ordinal, bounds, storage)?;
    Ok(entry
        .regions
        .iter()
        .map(|region| {
            let reference = labels.reference(&region.source)?;
            Ok(SourceRegion::new(reference, region.start, region.end)?)
        })
        .collect::<Result<_, _>>()
        .map(|regions| (OccurrenceKey::new(node, origin), regions)))
}

/// The rebuilt structural keys of an admitted package's graph (FR-322
/// "Operand index segments"): every id the package holds resolves its index
/// segments against this graph.
#[implements("NFR-141-AC-25")]
pub(crate) fn wire_graph(
    package: &CheckedPackageV2,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<WireGraph, WireIdError> {
    #[cfg(any(test, feature = "test-support"))]
    WIRE_GRAPH_BUILD_COUNT.with(|count| count.set(count.get() + 1));
    let graph = package.resolved_graph();
    let ids: Vec<_> = graph
        .nodes
        .iter()
        .map(|node| node.node_id.clone())
        .collect();
    WireGraph::with_operand_rows(&ids, &graph.operand_rows, bounds, storage)
}

/// Rebuild the same admitted graph through the caller-funded original codec.
/// Borrow node ids directly; no clone or intermediate id vector precedes
/// admission. The caller retains its original first work/storage/cancel stop.
#[implements("NFR-141-AC-25")]
pub(crate) fn wire_graph_with(
    package: &CheckedPackageV2,
    budget: &mut (impl filament_contract_model::CheckedTraversalBudget + ?Sized),
) -> Result<WireGraph, crate::wire_id::WireGraphPreparationError> {
    #[cfg(any(test, feature = "test-support"))]
    WIRE_GRAPH_BUILD_COUNT.with(|count| count.set(count.get() + 1));
    let graph = package.resolved_graph();
    WireGraph::try_with_operand_rows(
        graph.nodes.iter().map(|node| &node.node_id),
        &graph.operand_rows,
        budget,
    )
}

#[cfg(any(test, feature = "test-support"))]
thread_local! {
    static STRICT_READ_COUNT: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// How many strict I2 reads ([`read_checked_package_v2_at`]) this thread has
/// started.
#[cfg(any(test, feature = "test-support"))]
pub fn strict_read_count() -> usize {
    STRICT_READ_COUNT.with(std::cell::Cell::get)
}

#[cfg(any(test, feature = "test-support"))]
thread_local! {
    static WIRE_GRAPH_BUILD_COUNT: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Reset the current thread's count of constructed wire graphs.
#[cfg(any(test, feature = "test-support"))]
pub fn reset_wire_graph_build_count() {
    WIRE_GRAPH_BUILD_COUNT.with(|count| count.set(0));
}

/// Return the current thread's count of constructed wire graphs.
#[cfg(any(test, feature = "test-support"))]
pub fn wire_graph_build_count() -> usize {
    WIRE_GRAPH_BUILD_COUNT.with(std::cell::Cell::get)
}

fn package_source_map(
    graph: &WireGraph,
    entries: &[CheckedSourceMapEntry],
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Result<PackageSourceMap, SourceMapDefect>, filament_exact::Stop> {
    let mut occurrences = Vec::new();
    let mut labels = fsl_package_base::internal::source::SourceTextIndex::default();
    for entry in entries {
        match occurrence(graph, entry, &mut labels, bounds, storage)? {
            Ok(occurrence) => occurrences.push(occurrence),
            Err(defect) => return Ok(Err(defect)),
        }
    }
    Ok(PackageSourceMap::from_entries(occurrences).map_err(SourceMapDefect::Provenance))
}

/// Return the diagnostic code for one Contract IR checked-package refusal.
pub fn checked_package_refusal_code(code: CheckedPackageRefusalCode) -> Code {
    fsl_package_base::internal::checked_package_refusal_code(code)
}

/// The setting that raises each of IR's reader limits (FR-255's `i2.*`
/// rows).
pub(crate) const fn limit_setting(kind: CheckedPackageLimit) -> Setting {
    match kind {
        CheckedPackageLimit::Bytes => Setting::I2InputBytes,
        CheckedPackageLimit::Nodes => Setting::I2Nodes,
        CheckedPackageLimit::Edges => Setting::I2Edges,
        CheckedPackageLimit::Occurrences => Setting::I2Occurrences,
        CheckedPackageLimit::Diagnostics => Setting::I2Diagnostics,
    }
}

/// IR reported a pointer that is not RFC 6901 text.
const IR_POINTER_FAULT: InternalFault = InternalFault::new("I2", "ir-pointer-is-rfc-6901");

/// The loci named by a supplied artifact's reader refusals.
struct Artifact {
    identity: RawSourceRef,
}

impl Artifact {
    fn new(identity: RawSourceRef) -> Self {
        Self { identity }
    }

    /// `Locus::Artifact` at `pointer`.
    fn at(&self, pointer: JsonPointer) -> Locus {
        Locus::Artifact {
            identity: self.identity.clone(),
            pointer,
        }
    }

    /// `Locus::Artifact` at the pointer IR reported, or `None` when IR
    /// reported none. IR builds every pointer as RFC 6901 text, the grammar
    /// [`JsonPointer`] parses, so a pointer that does not parse is a broken
    /// invariant between IR and this reader, never a property of the bytes.
    fn at_ir(
        &self,
        pointer: Option<&filament_contract_model::JsonPointer>,
    ) -> Result<Option<Locus>, InternalFault> {
        let Some(pointer) = pointer else {
            return Ok(None);
        };
        match pointer.as_str().parse() {
            Ok(pointer) => Ok(Some(self.at(pointer))),
            Err(invalid) => {
                debug_assert!(false, "IR reported a non-RFC-6901 pointer: {invalid}");
                Err(IR_POINTER_FAULT)
            }
        }
    }
}

/// An I2 read that admitted canonical v2 bytes and matched the requested
/// library name to the package's manifest name (FR-087-AC-1, AC-3).
#[derive(Clone, Eq, PartialEq)]
#[doc(hidden)]
pub struct V2Read {
    /// The admitted package's structural exports.
    #[doc(hidden)]
    pub package: ImportView,
    /// The package source map (ADR-013 O-12), read from the wire's
    /// `source_map`.
    #[doc(hidden)]
    pub source_map: Arc<PackageSourceMap>,
    /// The ceilings this read enforced: the caller's [`V2ReadLimits`] as
    /// given.
    #[doc(hidden)]
    pub effective_limits: V2ReadLimits,
    /// IR's admitted package, supplied to a later read whose
    /// `dependency_selections` name it.
    #[doc(hidden)]
    pub admitted: Arc<CheckedPackageV2>,
    /// Typed timed-model projections reconstructed from the admitted graph.
    #[doc(hidden)]
    pub timed_models: Vec<TimedModelNodes>,
}

/// Debug writes every node key of the import view and the source map under
/// one table, so each node is written once.
impl DebugWith for V2Read {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        let V2Read {
            package,
            source_map,
            effective_limits,
            admitted,
            timed_models,
        } = self;
        f.debug_struct("V2Read")
            .field("package", &With(package, table))
            .field("source_map", &With(source_map, table))
            .field("effective_limits", effective_limits)
            .field("admitted", admitted)
            .field("timed_models", timed_models)
            .finish()
    }
}

impl std::fmt::Debug for V2Read {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        scoped(f, self)
    }
}

/// I2's own outcome, ADR-013 T-4's stage result (FR-322-AC-9): a verified
/// package, a refusal of the input, or a reached limit with no partial
/// package.
pub type V2ReadOutcome = Result<Staged<V2Read>, StageFailure<V2ReadRefusal>>;

/// A refused read.
fn refused(refusal: V2ReadRefusal) -> V2ReadOutcome {
    Err(StageFailure::Refused(refusal))
}

/// Read and verify `bytes` as a `filament.checked-package/v2` artifact claiming
/// library identity `identity` (ADR-011 §4 I2, all three verified-binding
/// conditions). A wire artifact carries no library identity of its own --
/// that is an FR-307 source-level fact the caller already knows (the import
/// declaration, or the compiled unit's own manifest) -- so it is supplied
/// here rather than read from the bytes.
/// `evidence` supplies selected domain package documents, admitted
/// dependency packages and supported features. The caller supplies the
/// package's expected name and the resources shared by its strict read.
pub fn read_checked_package_v2_at(
    bytes: &[u8],
    identity: LibraryName,
    artifact_identity: RawSourceRef,
    limits: V2ReadLimits,
    evidence: &CheckedPackageEvidence,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> V2ReadOutcome {
    #[cfg(any(test, feature = "test-support"))]
    STRICT_READ_COUNT.with(|count| count.set(count.get() + 1));
    bounds.poll().map_err(stopped_stage_failure)?;
    if bytes.len() > fsl_package_base::internal::read_limit_values(&limits).0 {
        // No locus: the byte ceiling refuses before the artifact is decoded.
        return Err(StageFailure::Limit(LimitExceeded::new(
            Setting::I2InputBytes,
            u64::try_from(fsl_package_base::internal::read_limit_values(&limits).0)
                .unwrap_or(u64::MAX),
            u128::try_from(bytes.len()).unwrap_or(u128::MAX),
        )));
    }
    match read_checked_package_bounded(bytes, limits.for_ir(), evidence, bounds, storage) {
        CheckedPackageDispatchResult::AdmittedV2(package) => {
            if package.name() != identity.as_str() {
                return refused(fsl_package_base::V2ReadRefusal::IdentityMismatch {
                    expected: identity,
                    actual: package.name().into(),
                    locus: Box::new(Locus::Artifact {
                        identity: artifact_identity,
                        pointer: "/name".parse().expect("static pointer is valid"),
                    }),
                });
            }
            let plan_refusal = match crate::internal::plan_candidate_refusal_bounded(
                &package, bounds, storage,
            ) {
                Ok(refusal) => refusal,
                Err(stop) => return Err(stopped_stage_failure(stop)),
            };
            if let Some(refusal) = plan_refusal {
                let locus = Artifact::new(artifact_identity)
                    .at_ir(refusal.loci.first().and_then(|locus| locus.path.as_ref()));
                return match locus {
                    Ok(locus) => refused(fsl_package_base::V2ReadRefusal::Envelope {
                        refusal: Box::new(refusal),
                        locus: locus.map(Box::new),
                    }),
                    Err(fault) => refused(fsl_package_base::V2ReadRefusal::Fault(fault)),
                };
            }
            let timed_models = match TimedModelNodes::from_admitted(&package, bounds, storage) {
                Ok(models) => models,
                Err(TimedModelReadFailure::Stopped(stop)) => return Err(stopped_stage_failure(stop)),
                Err(TimedModelReadFailure::Preparation(_)) => {
                    return refused(fsl_package_base::V2ReadRefusal::Fault(InternalFault::new(
                        "I2",
                        "admitted-timed-models-read-without-preparation",
                    )));
                }
                Err(TimedModelReadFailure::Shape(invariant)) => {
                    return refused(fsl_package_base::V2ReadRefusal::Fault(InternalFault::new(
                        "I2",
                        invariant.invariant(),
                    )));
                }
            };
            let model_correspondence = match model_correspondence::read(&package, bounds, storage) {
                Ok(rows) => rows,
                Err(model_correspondence::Failure::Stopped(stop)) => {
                    return Err(stopped_stage_failure(stop));
                }
                Err(model_correspondence::Failure::Malformed) => {
                    return refused(fsl_package_base::V2ReadRefusal::Fault(InternalFault::new(
                        "I2",
                        "admitted-model-correspondence-has-closed-preimage-shape",
                    )));
                }
            };
            let graph = match wire_graph(&package, bounds, storage) {
                Ok(graph) => graph,
                Err(WireIdError::Stopped(stop)) => return Err(stopped_stage_failure(stop)),
                Err(_) => {
                    return refused(fsl_package_base::V2ReadRefusal::Fault(InternalFault::new(
                        "I2",
                        "admitted-node-ids-rebuild-structural-keys",
                    )));
                }
            };
            let mut exports = Vec::new();
            for (node, key) in package.resolved_graph().nodes.iter().zip(graph.keys()) {
                let Some(declaration) = &node.declaration else {
                    continue;
                };
                let name = declaration
                    .qualified_name
                    .iter()
                    .map(AsRef::as_ref)
                    .collect::<Vec<&str>>()
                    .join("::");
                exports.push((name, key.clone()));
            }
            let source_map = match package_source_map(&graph, package.source_map(), bounds, storage)
            {
                Ok(Ok(source_map)) => source_map,
                Ok(Err(defect)) => {
                    return refused(fsl_package_base::V2ReadRefusal::SourceMap(defect));
                }
                Err(stop) => return Err(stopped_stage_failure(stop)),
            };
            drop(graph);
            let candidate = LibraryPackage {
                library: identity,
                imports: Vec::new(),
                exports,
                model_correspondence,
            };
            match ImportView::of(&candidate, bounds, storage) {
                Err(fsl_semantics::library::LibraryFailure::Stopped(stop)) => {
                    Err(stopped_stage_failure(stop))
                }
                Ok(view) => Ok(Staged::new(V2Read {
                    package: view,
                    source_map: Arc::new(source_map),
                    effective_limits: limits,
                    admitted: Arc::from(package),
                    timed_models,
                })),
                Err(fsl_semantics::library::LibraryFailure::Refused(refusal)) => {
                    refused(fsl_package_base::V2ReadRefusal::Structural(Box::new(refusal)))
                }
            }
        }
        CheckedPackageDispatchResult::Refused(refusal) => {
            let refusal =
                match crate::internal::locate_plan_candidate_refusal_bounded(
                    bytes, refusal, bounds, storage,
                ) {
                    Ok(refusal) => refusal,
                    Err(stop) => return Err(stopped_stage_failure(stop)),
                };
            let artifact = Artifact::new(artifact_identity);
            let locus =
                match artifact.at_ir(refusal.loci.first().and_then(|locus| locus.path.as_ref())) {
                    Ok(locus) => locus.map(Box::new),
                    Err(fault) => return refused(fsl_package_base::V2ReadRefusal::Fault(fault)),
                };
            refused(match (refusal.code, &refusal.contract_version, locus) {
                (CheckedPackageRefusalCode::UnknownContractVersion, Some(actual), Some(locus)) => {
                    fsl_package_base::V2ReadRefusal::UnsupportedVersion {
                        wire: fsl_package_base::internal::unsupported_wire(actual.clone()),
                        locus,
                    }
                }
                (_, _, locus) => fsl_package_base::V2ReadRefusal::Envelope {
                    refusal: Box::new(refusal),
                    locus,
                },
            })
        }
        CheckedPackageDispatchResult::CatalogUnavailable(_) => {
            refused(fsl_package_base::V2ReadRefusal::Fault(InternalFault::new(
                "I2",
                "operation-catalog-unavailable",
            )))
        }
        // The caller's bounds, cancellation or storage owner stopped the read:
        // no judgement of the package.
        CheckedPackageDispatchResult::Stopped(stop) => Err(stopped_stage_failure(stop)),
        CheckedPackageDispatchResult::Incomplete(CheckedPackageIncomplete {
            limit_kind: kind,
            limit,
            consumed,
            path,
        }) => match Artifact::new(artifact_identity).at_ir(path.as_ref()) {
            Ok(locus) => Err(StageFailure::Limit(
                LimitExceeded::new(limit_setting(kind), limit, u128::from(consumed)).at(locus),
            )),
            Err(fault) => refused(fsl_package_base::V2ReadRefusal::Fault(fault)),
        },
    }
}

/// Test-only convenience for fixtures whose bytes have no FR-001 caller
/// binding. Production reads must use [`read_checked_package_v2_at`].
#[cfg(any(test, feature = "test-support"))]
pub fn read_checked_package_v2(
    bytes: &[u8],
    identity: LibraryName,
    limits: V2ReadLimits,
    evidence: &CheckedPackageEvidence,
) -> V2ReadOutcome {
    let artifact_identity = match fixture_artifact_identity() {
        Ok(identity) => identity,
        Err(_) => {
            return refused(fsl_package_base::V2ReadRefusal::Fault(InternalFault::new(
                "I2",
                "static-fixture-artifact-identity-invalid",
            )));
        }
    };
    let (bounds, storage) = limits.execution_resources(&filament_exact::Cancel::new());
    read_checked_package_v2_at(
        bytes,
        identity,
        artifact_identity,
        limits,
        evidence,
        &bounds,
        &storage,
    )
}

#[cfg(any(test, feature = "test-support"))]
pub(crate) fn fixture_artifact_identity() -> Result<RawSourceRef, InvalidProvenance> {
    RawSourceRef::new("fsl-package-test", "fixture")
}

/// Why [`read_import_view`] built no import view (ADR-015 D-1 step 6).
#[derive(Debug, thiserror::Error)]
pub enum ImportViewRefusal {
    /// The checked root could not be emitted to recover its admission
    /// evidence for a byte-only reader call.
    #[error("the root package could not be emitted: {refusal}")]
    RootEmission {
        /// The emitter's refusal.
        refusal: Box<EmitRefusal>,
    },
    /// The package, or a package of its dependency closure, did not emit
    /// complete v2 bytes: the emitter refused (`Some`), or would omit nodes
    /// (`None`).
    #[error("the package {package} does not emit a complete checked package")]
    Emission {
        /// The library identity of the package that did not emit.
        package: LibraryName,
        /// The emitter's refusal, or `None` when the emission omits nodes.
        refusal: Option<Box<EmitRefusal>>,
    },
    /// A dependency selected an ancestor in the active reader traversal.
    #[error("dependency cycle through {identity}")]
    DependencyCycle {
        /// The first library selected twice on the current path.
        identity: LibraryName,
    },
    /// A closure entry names a library no package of the closure has.
    /// A broken invariant of `CheckedPackage::link_with`, which records
    /// only recomputed ids of packages it holds.
    #[error("the dependency {identity} is not held by the closure")]
    UnheldDependency {
        /// The closure entry's identity.
        identity: LibraryName,
    },
    /// The source identity supplied for a package is absent from its admitted
    /// source map.
    #[error("the source identity {identity:?} is not present in package {package}")]
    ArtifactIdentity {
        /// The library identity whose source map did not bind the identity.
        package: LibraryName,
        /// The producer-supplied source identity that failed binding.
        identity: RawSourceRef,
    },
    /// Evidence supplied for `package` conflicts with evidence already held
    /// under the same key.
    #[error("the evidence for {package} conflicts: {conflict}")]
    Evidence {
        /// The library identity whose evidence conflicted.
        package: LibraryName,
        /// The typed conflict, naming the exact key.
        conflict: filament_contract_model::CheckedPackageEvidenceInsertionError,
    },
    /// The I2 read of the package, or of a package of its closure, refused
    /// or reached a ceiling.
    #[error("the I2 read of {package} refused: {}", read_message(refusal))]
    Read {
        /// The library identity of the package whose read refused.
        package: LibraryName,
        /// The read's refusal or reached ceiling.
        refusal: Box<StageFailure<V2ReadRefusal>>,
    },
}

/// A readable account of an I2 read's refusal or reached ceiling.
fn read_message(refusal: &StageFailure<V2ReadRefusal>) -> String {
    match refusal {
        StageFailure::Refused(refusal) => refusal.to_string(),
        StageFailure::RefusedWithPayload(refusal, _) => refusal.to_string(),
        StageFailure::Limit(limit) => limit.to_string(),
        StageFailure::LimitWithPayload(limit, _) => limit.to_string(),
        StageFailure::Cancelled(cause) => format!("cancelled ({cause:?})"),
        StageFailure::Stopped(stop) => format!("stopped ({stop:?})"),
        StageFailure::Fault(fault) => {
            format!("internal fault ({}, {})", fault.stage(), fault.invariant())
        }
    }
}

impl ImportViewRefusal {
    /// What stopped the strict read, when no refusal ended it: a storage stop
    /// is a denied charge of `i2.read_storage_bytes` (FR-255-AC-51).
    pub fn stop(&self) -> Option<&filament_exact::Stop> {
        match self {
            Self::Read { refusal, .. } => match refusal.as_ref() {
                StageFailure::Stopped(stop) => Some(stop),
                StageFailure::Limit(_)
                | StageFailure::LimitWithPayload(..)
                | StageFailure::Refused(_)
                | StageFailure::RefusedWithPayload(..)
                | StageFailure::Cancelled(_)
                | StageFailure::Fault(_) => None,
            },
            Self::RootEmission { .. }
            | Self::Emission { .. }
            | Self::DependencyCycle { .. }
            | Self::UnheldDependency { .. }
            | Self::ArtifactIdentity { .. }
            | Self::Evidence { .. } => None,
        }
    }

    /// The catalog code.
    pub fn code(&self) -> Code {
        match self {
            Self::RootEmission { refusal } => refusal.code(),
            Self::Emission {
                refusal: Some(refusal),
                ..
            } => refusal.code(),
            Self::Emission { refusal: None, .. } => Code::UnsupportedProjection,
            Self::DependencyCycle { .. } => Code::InvalidPackage,
            Self::ArtifactIdentity { .. } => Code::InvalidSourceMap,
            Self::UnheldDependency { .. } | Self::Evidence { .. } => Code::RuntimeInvariant,
            Self::Read { refusal, .. } => match refusal.as_ref() {
                StageFailure::Refused(refusal) => refusal.code(),
                StageFailure::RefusedWithPayload(refusal, _) => refusal.code(),
                StageFailure::Limit(_) => Code::StageLimitExceeded,
                StageFailure::LimitWithPayload(_, _) => Code::StageLimitExceeded,
                StageFailure::Cancelled(_) => Code::Cancelled,
                StageFailure::Stopped(stop) => match stop {
                    filament_exact::Stop::Cancelled { .. } => Code::Cancelled,
                    filament_exact::Stop::ValueLimit { .. } => Code::StageLimitExceeded,
                    filament_exact::Stop::Physical(
                        filament_exact::PhysicalStop::WorkspaceLimit { .. },
                    ) => Code::StageLimitExceeded,
                    filament_exact::Stop::Physical(_) => Code::ResourceExhausted,
                    filament_exact::Stop::Semantic(_) => Code::RuntimeInvariant,
                },
                StageFailure::Fault(_) => Code::RuntimeInvariant,
            },
        }
    }
}
