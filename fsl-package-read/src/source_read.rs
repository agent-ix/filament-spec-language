// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source-package round-trip readers retained in the facade until the
//! CheckedPackage/writer cut.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use filament_contract_model::{CheckedPackageEvidence, CheckedPackageV2};
use filament_exact::NodeKey;
use filament_semantic_value::catalog::InternalFault;
use fsl_foundation::diagnostic::{StageFailure, Staged};
use fsl_foundation::source::provenance::PackageSourceMap;
use fsl_package_base::wire_id::WireIdError;
use fsl_package_base::{Emission, EmitLimits, TemporalClockSelection};
#[cfg(all(test, not(feature = "test-support")))]
#[path = "read/test_support.rs"]
pub(crate) mod tests;
#[cfg(feature = "test-support")]
#[path = "read/test_support.rs"]
#[doc(hidden)]
pub mod tests;
#[doc(hidden)]
pub use crate::internal::read::{
    emitted_hyper_identity, emitted_hyper_wrapper, emitted_state_graph_identity, hyper_wrappers,
    raw_source_ref, read_checked_package_v2_at, source_region, wire_graph, wire_graph_with, V2Read,
};
pub(crate) use crate::read::V2ReadLimits;
pub(crate) use crate::read::{
    AdmittedPackages, CheckedClockPlace, ImportViewRefusal, TimedModelError,
};
use fsl_semantics::library::{ImportView, LibraryName};
use fsl_semantics::model::intake::ModelPackageInput;
use ix_trace_rs::implements;

mod clause_root;
#[cfg(not(feature = "test-support"))]
mod equality_reader;
#[cfg(feature = "test-support")]
#[doc(hidden)]
pub mod equality_reader;
pub use equality_reader::equality_witness;
pub(crate) use equality_reader::{admitted_equality_from, equality_rows};
#[cfg(not(feature = "test-support"))]
pub(crate) mod selected_rows;
#[cfg(feature = "test-support")]
#[doc(hidden)]
pub mod selected_rows;
#[doc(hidden)]
pub use clause_root::emitted_identity as emitted_clause_identity;
pub(crate) use clause_root::resolve_clause_root_base;
pub use clause_root::{
    clause_roots, resolve_clause_root, retained_temporal_over, validate_temporal_clock_selection,
    ClauseRoot, ClauseRootUnresolved,
};
mod hybrid;
#[cfg(feature = "test-support")]
#[doc(hidden)]
pub use hybrid::value_type_of as hybrid_value_type_of;
pub(crate) use hybrid::{decimal_range_type_with_native, float_rounding_type_with_native};
pub use hybrid::{
    read_hybrid_items, read_hybrids, HybridExpressionLocation, HybridExpressionOccurrence, HybridOccurrenceCount, HybridRead, HybridReadError,
    PackageHybridReader, ReadHybridClaim, ReadHybridModel, SelectedHybrid, SelectedHybridReadError,
};
mod terminal;
pub use terminal::{
    read_terminal, read_terminals, resolve_terminals, PackageTerminal, PackageTerminalDeclaration,
    ReadTerminal, ReadTerminalDeclaration, TerminalResolveRefusal,
};
#[cfg(test)]
mod extraction_tests;
#[cfg(not(feature = "test-support"))]
mod identity_rows;
#[cfg(feature = "test-support")]
#[doc(hidden)]
pub mod identity_rows;
use fsl_package_base::CheckedPackage;
pub use identity_rows::identity_rows;

#[doc(hidden)]
pub type ClockPlaces = std::collections::BTreeMap<
    filament_contract_model::CheckedNodeId,
    Result<CheckedClockPlace, TimedModelError>,
>;

#[implements("FR-226-AC-13", "FR-940-AC-67", "FR-940-AC-77")]
pub(crate) fn compound_unit_with_native(
    package: &CheckedPackageV2,
    id: &filament_contract_model::CheckedNodeId,
    graph: &fsl_package_base::wire_id::WireGraph,
    caller: Option<&dyn crate::reader_protocol_projection::ReaderProvision>,
    native: Option<
        &dyn crate::reader_protocol_projection::preparation::native_type::NativeTypeProvision,
    >,
    exact: Option<(&filament_exact::Bounds, &filament_exact::StorageBudget)>,
    construct: impl FnOnce(
        Vec<(filament_exact::NodeKey, filament_exact::Integer)>,
    ) -> Result<
        filament_exact::UnitId,
        crate::reader_protocol_projection::TypeError,
    >,
) -> Result<Option<filament_exact::UnitId>, crate::reader_protocol_projection::TypeError> {
    use crate::reader_protocol_projection::TypeError;
    use filament_contract_model::{CheckedBindingNameKind, CheckedLiteralValue, CheckedTerm};
    // The plain route builds under the walk's own bounds and storage owner.
    let plain = || {
        exact.ok_or_else(|| {
            TypeError::Fault(InternalFault::new(
                "FR-390",
                "reader-type-reader-has-bounds",
            ))
        })
    };
    let work = |units| -> Result<(), TypeError> {
        if let Some(native) = native {
            native.work(units)?;
        }
        match caller {
            Some(caller) => caller.work(units).map_err(|_| TypeError::Preparation),
            None => Ok(()),
        }
    };
    let mut found = None;
    for node in &package.resolved_graph().nodes {
        work(1)?;
        let same = if let Some(native) = native {
            native.compare_ids(&node.node_id, id)?.is_eq()
        } else {
            match caller {
                Some(caller) => caller
                    .compare_ids(&node.node_id, id)
                    .map_err(|_| TypeError::Preparation)?
                    .is_eq(),
                None => node.node_id == *id,
            }
        };
        if same {
            work(node.node_tag.len())?;
            work(node.semantic_form.len())?;
            let kind = match native {
                Some(native) => native.kind(package, &node.node_id)?,
                None => package.node_kind(&node.node_id),
            };
            if kind
                == Some(filament_contract_model::CheckedNodeKind::ScalarType(
                    filament_contract_model::ScalarTypeForm::CompoundUnit,
                ))
            {
                found = Some(node);
                break;
            }
        }
    }
    let Some(node) = found else {
        return Ok(None);
    };
    let CheckedTerm::Aggregate { members, .. } = &node.body else {
        return Ok(None);
    };
    let mut terms = Vec::new();
    for member in members {
        work(1)?;
        let CheckedTerm::Aggregate { members, .. } = member else {
            return Ok(None);
        };
        let mut unit = None;
        let mut exponent = None;
        for member in members {
            work(1)?;
            let CheckedTerm::Binding { name, value, .. } = member else {
                return Ok(None);
            };
            work(name.as_ref().len())?;
            match name.kind() {
                CheckedBindingNameKind::Other("unit") => {
                    let CheckedTerm::Reference { target } = value.as_ref() else {
                        return Ok(None);
                    };
                    unit = if let Some(native) = native {
                        Some(native.key(graph, target)?)
                    } else {
                        match caller {
                            Some(caller) => Some(
                                caller
                                    .key(graph, target)
                                    .map_err(|_| TypeError::Preparation)?,
                            ),
                            None => {
                                let (bounds, storage) = plain()?;
                                match graph.key(target, bounds, storage) {
                                    Ok(key) => Some(key),
                                    Err(fsl_package_base::wire_id::WireIdError::Stopped(stop)) => {
                                        return Err(TypeError::Stopped(stop))
                                    }
                                    Err(_) => None,
                                }
                            }
                        }
                    };
                }
                CheckedBindingNameKind::Other("exponent") => {
                    let literal = if let Some(native) = native {
                        native.literal_read(value)?
                    } else {
                        match caller {
                            Some(caller) => caller
                                .literal_read(value)
                                .map_err(|_| TypeError::Preparation)?,
                            None => {
                                let (bounds, storage) = plain()?;
                                value.literal_read(bounds, storage)?
                            }
                        }
                    };
                    let Some(literal) = literal else {
                        return Ok(None);
                    };
                    let CheckedLiteralValue::Integer(value) = literal.value else {
                        return Ok(None);
                    };
                    exponent = Some(value);
                }
                _ => return Ok(None),
            }
        }
        let (Some(unit), Some(exponent)) = (unit, exponent) else {
            return Ok(None);
        };
        if let Some(caller) = caller {
            caller.work(1).map_err(|_| TypeError::Preparation)?;
            caller
                .storage(std::mem::size_of::<(
                    filament_exact::NodeKey,
                    filament_exact::Integer,
                )>())
                .map_err(|_| TypeError::Preparation)?;
            caller
                .allocation(terms.try_reserve_exact(1))
                .map_err(|_| TypeError::Preparation)?;
        }
        if let Some(native) = native {
            let additional = native.growth(
                terms.len(),
                terms.capacity(),
                std::mem::size_of::<(filament_exact::NodeKey, filament_exact::Integer)>(),
            )?;
            if additional != 0 {
                native.allocation(terms.try_reserve_exact(additional))?;
            }
        }
        terms.push((unit, exponent));
    }
    construct(terms).map(Some)
}

/// The native identity witness a reader-backed evaluation view projects over
/// (FR-390 "Evaluation witness supply"). `None` is a missing witness; the
/// reader validates a supplied one against the admitted package, so the
/// supplier asserts nothing about its own rows.
#[derive(Debug)]
pub struct EvaluationWitnesses {
    /// The complete selected identities, or `None` when the supplier has none.
    pub identities: Option<filament_contract_model::SelectedExactIdentities>,
}

/// Why a supplier could not produce its witness.
#[derive(Debug)]
pub enum WitnessSupplyFailure {
    /// The caller's native work or storage allowance was consumed.
    Exhausted(Box<filament_contract_model::ExactTypeProjectionError>),
    /// Producer row materialization was denied inline before an allocation.
    Rows(crate::NativeRowError),
    /// The supplier's own rows do not join the package it was built with.
    Fault,
}

/// Where a reader-backed evaluation view gets its identity witness (FR-390).
pub trait EvaluationWitnessSupplier {
    /// The witnesses for `admitted` under the caller's bounds and storage. Runs after the I2
    /// read admitted the package.
    ///
    /// # Errors
    ///
    /// [`WitnessSupplyFailure`] when the supplier cannot produce its witness.
    fn supply(
        &self,
        admitted: &CheckedPackageV2,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<EvaluationWitnesses, WitnessSupplyFailure>;
}

/// The supplier of the source route: the identity rows `emission` carries.
#[derive(Debug)]
pub struct SourceWitnessSupplier {
    emission: Arc<Emission>,
}

impl SourceWitnessSupplier {
    /// The supplier over the rows `emission` carries, sharing the emission
    /// the read admits rather than copying it.
    pub fn new(emission: &Arc<Emission>) -> Self {
        Self {
            emission: Arc::clone(emission),
        }
    }
}

impl EvaluationWitnessSupplier for SourceWitnessSupplier {
    fn supply(
        &self,
        admitted: &CheckedPackageV2,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<EvaluationWitnesses, WitnessSupplyFailure> {
        let exhausted = |error: filament_contract_model::ExactTypeProjectionError| {
            if fsl_semantics::model::intake::is_native_budget_denial(&error) {
                WitnessSupplyFailure::Exhausted(Box::new(error))
            } else {
                WitnessSupplyFailure::Fault
            }
        };
        let rows = crate::source_read::identity_rows::identity_rows(
            &self.emission,
            admitted,
            bounds,
            storage,
        )
        .map_err(|refusal| match refusal {
            crate::IdentityFileRefusal::Native(native) => exhausted(*native),
            crate::IdentityFileRefusal::Rows(rows) => WitnessSupplyFailure::Rows(rows),
            _ => WitnessSupplyFailure::Fault,
        })?;
        let identities =
            rows.selected(admitted, bounds, storage)
                .map_err(|refusal| match refusal {
                    crate::IdentityJoinFailure::Witness(_) => WitnessSupplyFailure::Fault,
                    crate::IdentityJoinFailure::Rows(denial) => WitnessSupplyFailure::Rows(denial),
                })?;
        // Identity rows already carry source tuples. Complete the selection
        // with model tuples, source units and source collection types, which
        // IR's whole-witness validation requires. Source enum rows use the
        // same identity-file join as the bytes route.
        let join_failure =
            |error: filament_contract_model::ExactTypeProjectionBoundedError| match error {
                filament_contract_model::ExactTypeProjectionBoundedError::Refused(_) => {
                    WitnessSupplyFailure::Fault
                }
                filament_contract_model::ExactTypeProjectionBoundedError::Stopped(stop) => {
                    WitnessSupplyFailure::Rows(crate::row_ledger::stopped("source_witness")(stop))
                }
            };
        let identities = identities
            .with_admitted_type_rows_bounded(
                admitted,
                self.emission.selected_tuple_declaration_rows(),
                self.emission.selected_source_unit_rows(),
                bounds,
                storage,
            )
            .map_err(join_failure)?;
        let collections = self
            .emission
            .selected_source_collection_rows()
            .iter()
            .enumerate()
            .map(|(index, row)| {
                fsl_package_base::selected_source_collection_row_to_ir(
                    row,
                    bounds,
                    storage,
                    filament_contract_model::NativeJoinLocus {
                        source: filament_contract_model::NativeJoinLocusSource::AdapterRow(index),
                        form: "selected_source_collection_row",
                    },
                )
            })
            .collect::<Result<Vec<_>, _>>()
            .map_err(WitnessSupplyFailure::Rows)?;
        let identities = identities
            .with_source_collection_rows_bounded(admitted, collections, bounds, storage)
            .map_err(join_failure)?;
        Ok(EvaluationWitnesses {
            identities: Some(identities),
        })
    }
}

/// Admit `emission`, the bytes `package` was emitted to (with the clock
/// selections of its temporal clauses, FR-050), and its dependency closure
/// through the I2 reader, and retain the successful read for evaluator use.
/// The closure is read under `cancel` and one `i2.read_storage_bytes` owner.
///
/// Refuses [`ImportViewRefusal::Emission`] for an emission that omits a node.
#[doc(hidden)]
#[implements("FR-640-AC-17")]
pub fn read_evaluation_emission<'package>(
    package: &'package CheckedPackage,
    emission: &Arc<Emission>,
    identity: LibraryName,
    domain_packages: &fsl_semantics::model::intake::ModelPackageInput,
    limits: V2ReadLimits,
    mut emissions: BTreeMap<LibraryName, Arc<Emission>>,
    witnesses: impl EvaluationWitnessSupplier + 'package,
    cancel: &filament_exact::Cancel,
) -> Result<AdmittedPackageRead<'package>, ImportViewRefusal> {
    let mut held = BTreeMap::new();
    hold_closure(package, &mut held);
    let (bounds, storage) = limits.read_resources(cancel);
    let mut reader = ClosureReader {
        held,
        domain_packages,
        admitted: BTreeMap::new(),
        limits,
        emissions: &emissions,
        bounds: &bounds,
        storage: &storage,
    };
    let read = reader.read_emitted(package, emission, identity.clone())?;
    let mut closure = reader.admitted;
    emissions.retain(|name, _| closure.contains_key(name));
    closure.insert(identity.clone(), Arc::clone(&read.admitted));
    let reader_nodes = reader_node_keys(&read.admitted, &bounds, &storage).map_err(|error| {
        ImportViewRefusal::Read {
            package: identity,
            refusal: Box::new(match error {
                WireIdError::Stopped(stop) => crate::read::stopped_stage_failure(stop),
                _ => StageFailure::Fault(InternalFault::new(
                    "FR-390",
                    "admitted-reader-graph-has-structural-keys",
                )),
            }),
        }
    })?;
    let admitted_identity = LibraryName::of_package(&read.admitted);
    Ok(AdmittedPackageRead {
        source: package,
        emission: Arc::clone(emission),
        witnesses: Box::new(witnesses),
        read,
        dependencies: crate::internal::read::admitted_packages_from_map(closure),
        dependency_emissions: emissions,
        reader_nodes,
        identity: admitted_identity,
        clause_roots: std::sync::Mutex::new(clause_root::ClauseRootCache::new(storage)),
    })
}

/// A run's strict read of a source package's own emission, borrowed by a later
/// lookup in place of emitting and reading that package a second time. Only
/// [`Self::new`] makes one, from the read itself, so the admitted package is
/// always paired with the package that emitted it; the caller states the
/// domain packages and clock selections it was read with.
#[derive(Clone, Copy)]
pub struct SourceRead<'a> {
    source: &'a CheckedPackage,
    roots: ClauseRootRead<'a>,
    emitted_bytes: usize,
    domain_packages: &'a ModelPackageInput,
    selections: &'a [TemporalClockSelection],
    limits: V2ReadLimits,
}

impl<'a> SourceRead<'a> {
    /// Whether this retained read belongs to the genuine checked source owner.
    /// The read's source/package association is established by its constructor.
    #[implements("FR-752-AC-24")]
    pub fn has_source_owner(&self, source: &CheckedPackage) -> bool {
        std::ptr::eq(self.source, source)
    }

    /// The borrow of `read`, which was read against `domain_packages` and
    /// whose bytes were emitted under `selections`.
    pub fn new(
        read: &'a AdmittedPackageRead<'_>,
        domain_packages: &'a ModelPackageInput,
        selections: &'a [TemporalClockSelection],
    ) -> Self {
        Self {
            source: read.source(),
            roots: read.root_lookup(),
            emitted_bytes: read.canonical_bytes().len(),
            domain_packages,
            selections,
            limits: read.effective_limits(),
        }
    }

    /// The admitted package.
    pub fn admitted(&self) -> &'a CheckedPackageV2 {
        self.roots.admitted()
    }

    /// The admitted package, when emitting `package` under `selections` and
    /// `emit` and reading those bytes back would repeat this read: the same
    /// package, domain packages (by identity of the borrowed input) and clock
    /// selections, bytes within `fsl_package_base::internal::emit_limit_values(&emit).0` and the same `i2.*`
    /// limits. The native-join storage ceiling is not compared,
    /// since a node lookup performs no native join. `None` otherwise, and the
    /// caller reads its own, so each of its limits still applies.
    pub fn read_for(
        &self,
        package: &CheckedPackage,
        domain_packages: &ModelPackageInput,
        selections: &[TemporalClockSelection],
        emit: EmitLimits,
    ) -> Option<ClauseRootRead<'a>> {
        let asked = fsl_package_base::internal::read_limits_with_storage(
            emit.read_limits(),
            fsl_package_base::internal::read_limit_values(&self.limits).1,
        );
        let fits = u64::try_from(self.emitted_bytes)
            .is_ok_and(|bytes| bytes <= fsl_package_base::internal::emit_limit_values(&emit).0);
        (self.has_source_owner(package)
            && std::ptr::eq(self.domain_packages, domain_packages)
            && self.selections == selections
            && self.limits == asked
            && fits)
            .then_some(self.roots)
    }
}

/// A borrowed admitted graph and the clause-root metadata scoped to it.
#[derive(Clone, Copy)]
pub struct ClauseRootRead<'a> {
    admitted: &'a CheckedPackageV2,
    cache: &'a std::sync::Mutex<clause_root::ClauseRootCache>,
}

impl<'a> ClauseRootRead<'a> {
    /// The graph belonging to this read's cache.
    pub fn admitted(self) -> &'a CheckedPackageV2 {
        self.admitted
    }

    /// Resolve a temporal occurrence under this read's own storage owner.
    ///
    /// # Errors
    /// Returns an unresolved occurrence (inner) or a cancellation or real
    /// allocation stop (outer).
    #[implements("NFR-160-AC-3")]
    pub fn clause_root(
        self,
        occurrence: &filament_semantic_value::provenance::OccurrenceKey,
        bounds: &filament_exact::Bounds,
    ) -> Result<Result<ClauseRoot, ClauseRootUnresolved>, filament_exact::Stop> {
        bounds.poll()?;
        self.cache
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .resolve(self.admitted, occurrence, bounds)
    }
}

/// A successful I2 read retained with the package that emitted its bytes.
///
/// This is the only constructor path for a reader-backed evaluation view;
/// callers cannot pair an admitted IR graph with an unrelated FSL package.
pub struct AdmittedPackageRead<'package> {
    source: &'package CheckedPackage,
    emission: Arc<Emission>,
    /// The supplier view creation asks for the identity witness, on the
    /// same native budget as the validation and projection that follow.
    witnesses: Box<dyn EvaluationWitnessSupplier + 'package>,
    read: V2Read,
    dependencies: AdmittedPackages,
    /// Inputs actually read by this admission. Projection validates each
    /// witness against that same admitted package on its native budget.
    dependency_emissions: BTreeMap<LibraryName, Arc<Emission>>,
    reader_nodes: std::collections::HashSet<NodeKey>,
    clause_roots: std::sync::Mutex<clause_root::ClauseRootCache>,
    /// The admitted package's identity, read from its `name()` and never
    /// from the source package (FR-940 `identity`).
    identity: LibraryName,
}

impl AdmittedPackageRead<'_> {
    /// The structural exports admitted for this package.
    pub fn import_view(&self) -> &ImportView {
        &self.read.package
    }

    /// The admitted package the reader returned for these bytes.
    pub fn admitted(&self) -> &CheckedPackageV2 {
        &self.read.admitted
    }

    /// The exact canonical checked-package/v2 bytes this reader admitted.
    ///
    /// The bytes come from the retained emission used by the strict reader;
    /// callers cannot pair this read with a separately supplied byte slice.
    pub fn canonical_bytes(&self) -> &[u8] {
        self.emission.package().bytes()
    }

    /// Borrow this admitted graph and its owner-local lookup.
    pub fn root_lookup(&self) -> ClauseRootRead<'_> {
        ClauseRootRead {
            admitted: self.admitted(),
            cache: &self.clause_roots,
        }
    }

    /// Borrow the original artifact and its admitted graph as one authority.
    pub fn canonical_binding(&self) -> crate::CanonicalPackageBinding<'_> {
        crate::CanonicalPackageBinding::from_source(self)
    }

    #[implements("FR-1051-AC-43")]
    pub(crate) fn dependency_read(
        &self,
        identity: &LibraryName,
    ) -> Option<(Arc<CheckedPackageV2>, &Emission)> {
        let emission: &Emission = self.dependency_emissions.get(identity)?;
        let package = self.dependencies.shared_package(identity)?;
        Some((package, emission))
    }

    /// The admitted package's identity (FR-940 `identity`).
    pub(crate) fn admitted_identity(&self) -> &LibraryName {
        &self.identity
    }

    /// The in-process package whose emission these bytes are.
    pub fn source(&self) -> &CheckedPackage {
        self.source
    }

    /// The emission the strict reader admitted: its v2 bytes are the ones
    /// this read holds, which a provider request carries (FSpec FR-331
    /// `request.package`).
    pub fn emission(&self) -> &Emission {
        &self.emission
    }

    /// The source map retained from the successful I2 read.
    pub fn source_map(&self) -> &PackageSourceMap {
        &self.read.source_map
    }

    /// The exact ceilings enforced by the successful I2 read.
    pub fn effective_limits(&self) -> V2ReadLimits {
        self.read.effective_limits
    }

    /// Every package admitted from this package's dependency closure,
    /// including the root package.
    pub fn admitted_packages(&self) -> &AdmittedPackages {
        &self.dependencies
    }

    /// Create the evaluation view over this successful I2 read. Every
    /// protocol slot of the package is projected here, once (FR-390). A slot
    /// walk whose applications and `protocol_locations` rows do not pair, or
    /// whose expression has no projection, refuses the whole view.
    #[implements("FR-640-AC-17")]
    pub fn evaluation_view(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<
        crate::evaluation_view::AdmittedEvaluationView<'_>,
        crate::evaluation_view::ViewFailure,
    > {
        #[cfg(test)]
        {
            self.evaluation_view_inner(bounds, storage, false)
        }
        #[cfg(not(test))]
        {
            self.evaluation_view_inner(bounds, storage)
        }
    }

    #[cfg(test)]
    pub(crate) fn evaluation_view_with_legacy_paths(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<
        crate::evaluation_view::AdmittedEvaluationView<'_>,
        crate::evaluation_view::ViewFailure,
    > {
        self.evaluation_view_inner(bounds, storage, true)
    }

    fn evaluation_view_inner(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
        #[cfg(test)] use_legacy_paths: bool,
    ) -> Result<
        crate::evaluation_view::AdmittedEvaluationView<'_>,
        crate::evaluation_view::ViewFailure,
    > {
        use crate::evaluation_view::ViewFailure;
        use crate::reader_protocol_projection::PackageRefusal;
        let source_nodes: Vec<_> = self
            .source
            .checker_record()
            .semantic_graph()
            .nodes()
            .map(|node| node.key())
            .collect();
        let fault = || {
            ViewFailure::Fault(InternalFault::new(
                "FR-390",
                "reader-selected-identities-are-admitted",
            ))
        };
        let within = fsl_semantics::check::node_keys_within(
            source_nodes.iter().map(|key| self.settled_node_key(key)),
            &self.reader_nodes,
            bounds,
            storage,
        )
        .map_err(ViewFailure::Stopped)?;
        if !within {
            return Err(ViewFailure::ReaderSourceMismatch(InternalFault::new(
                "FR-390",
                "reader-evaluation-view-retains-source-nodes",
            )));
        }
        let witness = |refusal: crate::bare::IdentityWitnessRefusal| {
            ViewFailure::Unsupported(Box::new(
                crate::reader_protocol_projection::UnsupportedView::witness(
                    self.emission.package().name(),
                    refusal.into(),
                ),
            ))
        };
        let supplied = match self.witnesses.supply(&self.read.admitted, bounds, storage) {
            Ok(supplied) => supplied,
            Err(WitnessSupplyFailure::Exhausted(native)) => {
                return Err(native.stop.map_or_else(fault, ViewFailure::Stopped));
            }
            Err(WitnessSupplyFailure::Rows(rows)) => {
                return Err(rows.into_stop().map_or_else(|_| fault(), ViewFailure::Stopped));
            }
            Err(WitnessSupplyFailure::Fault) => return Err(fault()),
        };
        let Some(supplied) = &supplied.identities else {
            return Err(witness(crate::bare::IdentityWitnessRefusal::Missing));
        };
        let identities = supplied
            .validate_and_rebind_bounded(&self.read.admitted, bounds, storage)
            .map_err(|failure| {
                use filament_contract_model::ExactTypeProjectionBoundedError::{Refused, Stopped};
                use filament_contract_model::ExactTypeProjectionErrorCode as Code;
                let refusal = match failure {
                    Refused(refusal) => refusal,
                    Stopped(stop) => return ViewFailure::Stopped(stop),
                };
                match refusal.code {
                    Code::Stopped => fault(),
                    Code::ForeignNode
                    | Code::MismatchedIdentityWitness
                    | Code::ConflictingIdentityWitness => {
                        witness(crate::bare::IdentityWitnessRefusal::Foreign)
                    }
                    Code::UnknownNode
                    | Code::UnavailableIdentityWitness
                    | Code::IncompleteIdentityWitness
                    | Code::UnresolvedSelectedDeclaration => {
                        witness(crate::bare::IdentityWitnessRefusal::Unknown)
                    }
                    // A code the whole-witness validation does not produce.
                    Code::UnsupportedExactType => fault(),
                }
            })?;
        let dependencies = self
            .dependency_emissions
            .iter()
            .map(|(identity, emission)| {
                let admitted = self.dependencies.package(identity).ok_or_else(fault)?;
                Ok((admitted, emission))
            })
            .collect::<Result<Vec<_>, ViewFailure>>()?;
        let requests = self
            .slot_requests(bounds, storage)
            .map_err(ViewFailure::Stopped)?;
        #[cfg(test)]
        let slots = if use_legacy_paths {
            crate::reader_protocol_projection::project_package_legacy(
                &self.read.admitted,
                &self.emission,
                self.emission.package().name(),
                requests,
                identities,
                &dependencies,
                bounds,
                storage,
            )
        } else {
            crate::reader_protocol_projection::project_package(
                &self.read.admitted,
                &self.emission,
                self.emission.package().name(),
                requests,
                identities,
                &dependencies,
                bounds,
                storage,
            )
        }
        .map_err(|refusal| match refusal {
            PackageRefusal::Unsupported(view) => ViewFailure::Unsupported(Box::new(view)),
            PackageRefusal::Fault(fault) => ViewFailure::Fault(fault),
            PackageRefusal::Exhausted(native) =>
                native.into_stop().map_or_else(|_| fault(), ViewFailure::Stopped),
        })?;
        #[cfg(not(test))]
        let slots = crate::reader_protocol_projection::project_package(
            &self.read.admitted,
            &self.emission,
            self.emission.package().name(),
            requests,
            identities,
            &dependencies,
            bounds,
            storage,
        )
        .map_err(|refusal| match refusal {
            PackageRefusal::Unsupported(view) => ViewFailure::Unsupported(Box::new(view)),
            PackageRefusal::Fault(fault) => ViewFailure::Fault(fault),
            PackageRefusal::Exhausted(native) =>
                native.into_stop().map_or_else(|_| fault(), ViewFailure::Stopped),
        })?;
        Ok(crate::evaluation_view::AdmittedEvaluationView::reader(
            self, slots,
        ))
    }

    /// Every slot of every emitted protocol, as FR-383's site-name registry
    /// lists it, with its root, origin name and binders in local-slot order.
    /// The source package selects the slots and names their binders; their
    /// expressions come from the admitted graph alone.
    fn slot_requests(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Vec<crate::reader_protocol_projection::SlotRequest>, filament_exact::Stop> {
        let graph = self.source.checker_record();
        let mut requests = Vec::new();
        let mut seen = BTreeSet::new();
        for protocol in graph.checked().protocols() {
            let Some(keys) = graph.checked().protocol_node_keys(protocol.name()) else {
                continue;
            };
            for body in crate::protocol_selection::slot_bodies(protocol) {
                let location = body.root().location();
                let root = crate::protocol_selection::root_node(self.source, body, bounds, storage)?;
                let (Some(origin), Some(root)) =
                    (crate::protocol_selection::slot_origin(body), root)
                else {
                    continue;
                };
                let root = self.settled_node_key(&root).clone();
                if !self.reader_nodes.contains(&root) || !seen.insert(location) {
                    continue;
                }
                let binders = keys
                    .expressions()
                    .iter()
                    .find(|expression| expression.location() == location)
                    .map(|expression| {
                        expression
                            .binders()
                            .iter()
                            .map(|binder| self.settled_node_key(binder.node()).clone())
                            .collect()
                    })
                    .unwrap_or_default();
                requests.push(crate::reader_protocol_projection::SlotRequest {
                    root,
                    origin: origin.to_owned(),
                    binders,
                    level_offset: 0,
                });
            }
        }
        Ok(requests)
    }

    pub(crate) fn source_package(&self) -> &CheckedPackage {
        self.source
    }

    pub(crate) fn has_node(&self, node: &NodeKey) -> bool {
        self.reader_nodes.contains(self.settled_node_key(node))
    }

    pub(crate) fn settled_node_key<'a>(&'a self, source_key: &'a NodeKey) -> &'a NodeKey {
        fsl_package_base::internal::source_node_rekeys(&self.emission, self.source)
            .and_then(|keys| keys.get(source_key))
            .unwrap_or(source_key)
    }
}

fn reader_node_keys(
    package: &CheckedPackageV2,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<std::collections::HashSet<NodeKey>, WireIdError> {
    let graph = wire_graph(package, bounds, storage)?;
    package
        .resolved_graph()
        .nodes
        .iter()
        .map(|node| graph.key(&node.node_id, bounds, storage))
        .collect()
}

/// Supply `evidence` with the admitted package of every entry of
/// `package`'s `dependency_selections`, each read as [`read_import_view`]
/// reads it under `limits`, with the supplied `domain_packages`: for a caller
/// that reads `package`'s own bytes itself.
#[doc(hidden)]
pub fn supply_closure(
    package: &CheckedPackage,
    domain_packages: &fsl_semantics::model::intake::ModelPackageInput,
    limits: V2ReadLimits,
    emissions: &BTreeMap<LibraryName, Arc<Emission>>,
    evidence: &mut CheckedPackageEvidence,
    cancel: &filament_exact::Cancel,
) -> Result<(), ImportViewRefusal> {
    let mut held = BTreeMap::new();
    hold_closure(package, &mut held);
    let (bounds, storage) = limits.read_resources(cancel);
    ClosureReader {
        held,
        domain_packages,
        admitted: BTreeMap::new(),
        limits,
        emissions,
        bounds: &bounds,
        storage: &storage,
    }
    .supply(package, evidence)
}

/// Every library of `root`'s dependency closure, by recomputed library name,
/// as `root` linked it.
#[implements("FR-640-AC-17")]
fn hold_closure<'p>(
    root: &'p CheckedPackage,
    held: &mut BTreeMap<LibraryName, &'p CheckedPackage>,
) {
    let mut pending = vec![root];
    while let Some(package) = pending.pop() {
        for (id, dependency) in package.dependencies() {
            if held.insert(id.clone(), dependency.as_ref()).is_none() {
                pending.push(dependency);
            }
        }
    }
}

/// One [`read_import_view`] call's reads: each package of the closure is
/// admitted at most once.
struct ClosureReader<'p> {
    held: BTreeMap<LibraryName, &'p CheckedPackage>,
    domain_packages: &'p fsl_semantics::model::intake::ModelPackageInput,
    admitted: BTreeMap<LibraryName, Arc<CheckedPackageV2>>,
    limits: V2ReadLimits,
    emissions: &'p BTreeMap<LibraryName, Arc<Emission>>,
    bounds: &'p filament_exact::Bounds,
    storage: &'p filament_exact::StorageBudget,
}

impl ClosureReader<'_> {
    /// `package`'s `emission`, read under `identity`, with its closure's
    /// admitted packages supplied first.
    fn read_emitted(
        &mut self,
        package: &CheckedPackage,
        emission: &Emission,
        identity: LibraryName,
    ) -> Result<V2Read, ImportViewRefusal> {
        if !fsl_package_base::Emission::omitted(emission).is_empty() {
            return Err(ImportViewRefusal::Emission {
                package: identity,
                refusal: None,
            });
        }
        let mut evidence = fsl_package_base::Emission::evidence(emission).clone();
        for (selected, document) in self.domain_packages.iter() {
            evidence
                .insert_domain_package_document(selected.as_str(), document.to_json_bytes())
                .map_err(|conflict| ImportViewRefusal::Evidence {
                    package: identity.clone(),
                    conflict,
                })?;
        }
        self.supply(package, &mut evidence)?;
        let mut read = read_checked_package_v2_at(
            emission.package().bytes(),
            identity.clone(),
            package.checker_record().source().clone(),
            self.limits,
            &evidence,
            self.bounds,
            self.storage,
        )
        .map(Staged::into_value)
        .map_err(|refusal| ImportViewRefusal::Read {
            package: identity,
            refusal: Box::new(refusal),
        })?;
        // The strict reader has validated the complete source correspondence
        // from the canonical bytes. Share the producer's allocation only
        // when it represents that exact admitted correspondence.
        if read.source_map.as_ref() == emission.source_map() {
            read.source_map = emission.source_map_shared();
        }
        Ok(read)
    }

    /// Supply `evidence` with the admitted package of every direct selection
    /// in `package`'s lock.
    fn supply(
        &mut self,
        package: &CheckedPackage,
        evidence: &mut CheckedPackageEvidence,
    ) -> Result<(), ImportViewRefusal> {
        self.admit_closure(package)?;
        for (dependency, _) in package.direct_dependency_selections() {
            let admitted = self.admitted.get(dependency).ok_or_else(|| {
                ImportViewRefusal::UnheldDependency {
                    identity: dependency.clone(),
                }
            })?;
            evidence
                .insert_dependency_package(dependency.as_str(), Arc::clone(admitted))
                .map_err(|conflict| ImportViewRefusal::Evidence {
                    package: dependency.clone(),
                    conflict,
                })?;
        }
        Ok(())
    }

    /// Admits every package of `package`'s closure, each read once and only
    /// after the packages it depends on, over an explicit stack so a
    /// dependency chain of any length reads on a constant native stack
    /// (ADR-030 D-1).
    #[implements("FR-640-AC-17")]
    fn admit_closure(&mut self, package: &CheckedPackage) -> Result<(), ImportViewRefusal> {
        // (library identity, whether its dependencies are queued)
        let mut pending: Vec<(LibraryName, bool)> = package
            .direct_dependency_selections()
            .rev()
            .map(|(identity, _)| (identity.clone(), false))
            .collect();
        // A finite tree may select two versions of one name. The held
        // identity map can then have a cycle even when the tree has none.
        let mut active = BTreeSet::new();
        while let Some((identity, expanded)) = pending.pop() {
            if self.admitted.contains_key(&identity) {
                continue;
            }
            let held =
                *self
                    .held
                    .get(&identity)
                    .ok_or_else(|| ImportViewRefusal::UnheldDependency {
                        identity: identity.clone(),
                    })?;
            if !expanded {
                if identity.as_str() == package.checked().package_name()
                    || !active.insert(identity.clone())
                {
                    return Err(ImportViewRefusal::DependencyCycle { identity });
                }
                pending.push((identity, true));
                for (dependency, _) in held.direct_dependency_selections().rev() {
                    if active.contains(dependency) {
                        return Err(ImportViewRefusal::DependencyCycle {
                            identity: dependency.clone(),
                        });
                    }
                    if !self.admitted.contains_key(dependency) {
                        pending.push((dependency.clone(), false));
                    }
                }
                continue;
            }
            let emission =
                self.emissions
                    .get(&identity)
                    .ok_or_else(|| ImportViewRefusal::Emission {
                        package: identity.clone(),
                        refusal: None,
                    })?;
            let read = self.read_emitted(held, emission, identity.clone())?;
            active.remove(&identity);
            self.admitted.insert(identity, read.admitted);
        }
        Ok(())
    }
}
