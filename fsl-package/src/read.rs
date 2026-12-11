// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source-package round-trip readers retained in the facade until the
//! CheckedPackage/writer cut.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use filament_contract_model::{CheckedPackageEvidence, CheckedPackageV2};
use filament_exact::NodeKey;
use filament_semantic_value::catalog::InternalFault;
use fsl_foundation::diagnostic::{Code, StageFailure, Staged};
use fsl_foundation::source::provenance::PackageSourceMap;
use fsl_package_base::wire_id::WireIdError;
use fsl_package_base::{Emission, EmitLimits, EmitRefusal, TemporalClockSelection};
#[cfg(test)]
pub(crate) use fsl_package_read::internal::read::tests;
pub(crate) use fsl_package_read::internal::read::{
    emitted_hyper_identity, emitted_hyper_wrapper, emitted_state_graph_identity, hyper_wrappers,
    raw_source_ref, read_checked_package_v2_at, source_region, wire_graph, wire_graph_with, V2Read,
};
#[cfg(test)]
pub(crate) use fsl_package_read::internal::read::{
    read_checked_package_v2, read_v2, reset_wire_graph_build_count, strict_read_count,
    wire_graph_build_count, Read,
};
pub use fsl_package_read::{
    checked_package_refusal_code, hyper_roots, resolve_hyper_root, resolve_schedulability_root,
    resolve_state_graph_root, schedulability_roots, state_graph_roots, CheckedClockPlace,
    CheckedConstraintTarget, CheckedGuardPart, CheckedGuardQuantifier, CheckedResetTarget,
    CheckedTimeSource, CheckedTimeSourceKind, ClockComparison, ClockConstraintNode, ClockGuardNode,
    ClockPathStep, ClockResetNode, HyperRoot, HyperRootUnresolved, ImportViewRefusal,
    ResolvedClockPathStep, SchedulabilityRoot, SourceMapDefect, StateGraphKind, StateGraphRoot,
    TimeInvariantNode, TimedLiteralTypes, TimedModelError, TimedModelNodes, TimedNodeMetadata,
    UnsupportedWire, UrgencyNode, V2ReadLimits, V2ReadRefusal,
};
use fsl_semantics::library::{ImportView, LibraryName, LibraryPackage};
use fsl_semantics::model::intake::ModelPackageInput;
use ix_trace_rs::implements;

mod clause_root;
pub(crate) mod equality_reader;
pub(crate) mod selected_rows;
pub use clause_root::{clause_roots, resolve_clause_root, ClauseRoot, ClauseRootUnresolved};
pub(crate) use clause_root::{
    emitted_identity as emitted_clause_identity, resolve_clause_root_base,
};
mod hybrid;
#[cfg(test)]
pub(crate) use hybrid::value_type_of as hybrid_value_type_of;
pub(crate) use hybrid::{decimal_range_type_using, float_rounding_type_using};
pub use hybrid::{read_hybrids, HybridRead, HybridReadError, ReadHybridClaim, ReadHybridModel};
mod terminal;
pub use terminal::{
    read_terminal, read_terminals, resolve_terminals, PackageTerminal, PackageTerminalDeclaration,
    ReadTerminal, ReadTerminalDeclaration, TerminalResolveRefusal,
};
#[cfg(test)]
mod extraction_tests;
pub(crate) mod identity_rows;
use crate::checked::CheckedPackage;

pub(crate) type ClockPlaces = std::collections::BTreeMap<
    filament_contract_model::CheckedNodeId,
    Result<CheckedClockPlace, TimedModelError>,
>;

/// Borrow an admitted compound unit's original scalar parts under the
/// optional reader preparation budget.
pub(crate) fn compound_unit_using(
    package: &CheckedPackageV2,
    id: &filament_contract_model::CheckedNodeId,
    graph: &fsl_package_base::wire_id::WireGraph,
    caller: Option<&dyn crate::reader_protocol_projection::ReaderProvision>,
) -> Result<Option<filament_exact::UnitId>, crate::reader_protocol_projection::TypeError> {
    use crate::reader_protocol_projection::TypeError;
    use filament_contract_model::{CheckedBindingNameKind, CheckedLiteralValue, CheckedTerm};
    let work = |units| -> Result<(), TypeError> {
        match caller {
            Some(caller) => caller.work(units).map_err(|_| TypeError::Preparation),
            None => Ok(()),
        }
    };
    let mut found = None;
    for node in &package.resolved_graph().nodes {
        work(1)?;
        let same = match caller {
            Some(caller) => caller
                .compare_ids(&node.node_id, id)
                .map_err(|_| TypeError::Preparation)?
                .is_eq(),
            None => node.node_id == *id,
        };
        if same {
            work(node.node_tag.len())?;
            work(node.semantic_form.len())?;
            if package.node_kind(&node.node_id)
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
                    unit = match caller {
                        Some(caller) => Some(
                            caller
                                .key(graph, target)
                                .map_err(|_| TypeError::Preparation)?,
                        ),
                        None => graph.key(target).ok(),
                    };
                }
                CheckedBindingNameKind::Other("exponent") => {
                    let literal = match caller {
                        Some(caller) => caller
                            .literal_read(value)
                            .map_err(|_| TypeError::Preparation)?,
                        None => value.literal_read(),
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
        terms.push((unit, exponent));
    }
    Ok(Some(filament_exact::UnitId::compound(terms)))
}

/// ADR-015 D-1 step 6: read `package`'s `emission` through the I2
/// reader under the expected `identity`, into an [`ImportView`]. The lock is checked against the
/// emission's own evidence of the artifacts it compiled against, against
/// `domain_packages` (FR-056's package input, by identity) for
/// its `model_root` nodes, and against the admitted package of every entry
/// of its `dependency_selections` (FSpec FR-322-AC-36): taken from
/// `admitted`, by library name, where an earlier read admitted it, and
/// otherwise read the same way from the closure `package` holds. Every
/// package this read admits, `package` among them, is added to `admitted`
/// for the next read. Every read runs under `limits`, the caller's `i2.*`
/// ceilings.
///
/// The artifact evidence is vacuous by construction: it is the emission's
/// own record of what it compiled against, so it cannot disagree with the
/// lock. The authority for a library is its source compile (ADR-015 D-1);
/// this read only turns the emitted bytes into the view E3 resolves
/// against, through the one verified-binding path (ADR-011 §4).
pub(crate) fn read_import_view_from_closure(
    package: &CheckedPackage,
    emission: &Emission,
    identity: LibraryName,
    domain_packages: &fsl_semantics::model::intake::ModelPackageInput,
    admitted: &mut AdmittedPackages,
    limits: V2ReadLimits,
    emissions: &BTreeMap<LibraryName, Emission>,
) -> Result<ImportView, ImportViewRefusal> {
    let mut held = BTreeMap::new();
    hold_closure(package, &mut held);
    let mut reader = ClosureReader {
        held,
        domain_packages,
        admitted: std::mem::take(&mut admitted.0),
        limits,
        emissions,
    };
    let read = reader.read_emitted(package, emission, identity.clone());
    admitted.0 = reader.admitted;
    let read = read?;
    admitted.0.insert(identity, Arc::clone(&read.admitted));
    Ok(read.package)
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
    /// The witnesses for `admitted`, charged to `budget`. Runs after the I2
    /// read admitted the package.
    ///
    /// # Errors
    ///
    /// [`WitnessSupplyFailure`] when the supplier cannot produce its witness.
    fn supply(
        &self,
        admitted: &CheckedPackageV2,
        budget: &mut filament_contract_model::NativeJoinBudget,
    ) -> Result<EvaluationWitnesses, WitnessSupplyFailure>;
}

/// The supplier of the source route: the identity rows `emission` carries.
#[derive(Debug)]
pub struct SourceWitnessSupplier {
    emission: Emission,
}

impl SourceWitnessSupplier {
    /// The supplier over the rows `emission` carries.
    pub fn new(emission: &Emission) -> Self {
        Self {
            emission: emission.clone(),
        }
    }
}

impl EvaluationWitnessSupplier for SourceWitnessSupplier {
    fn supply(
        &self,
        admitted: &CheckedPackageV2,
        budget: &mut filament_contract_model::NativeJoinBudget,
    ) -> Result<EvaluationWitnesses, WitnessSupplyFailure> {
        let exhausted = |error: filament_contract_model::ExactTypeProjectionError| {
            if fsl_semantics::model::intake::is_native_budget_denial(&error) {
                WitnessSupplyFailure::Exhausted(Box::new(error))
            } else {
                WitnessSupplyFailure::Fault
            }
        };
        let rows = crate::read::identity_rows::identity_rows(&self.emission, admitted, budget)
            .map_err(|refusal| match refusal {
                crate::IdentityFileRefusal::Native(native) => exhausted(*native),
                crate::IdentityFileRefusal::Rows(rows) => WitnessSupplyFailure::Rows(rows),
                _ => WitnessSupplyFailure::Fault,
            })?;
        let identities = rows
            .selected(admitted, budget)
            .map_err(|refusal| match refusal {
                crate::IdentityJoinFailure::Exhausted(denial) => exhausted(*denial),
                crate::IdentityJoinFailure::Witness(_) => WitnessSupplyFailure::Fault,
                crate::IdentityJoinFailure::Rows(denial) => WitnessSupplyFailure::Rows(denial),
            })?;
        // Identity rows already carry source tuples. Complete the selection
        // with model tuples and source units. Source enum rows use the same
        // identity-file join as the bytes route.
        let identities = identities
            .with_admitted_type_rows(
                admitted,
                self.emission.selected_tuple_declaration_rows(),
                self.emission.selected_source_unit_rows(),
                budget,
            )
            .map_err(exhausted)?;
        Ok(EvaluationWitnesses {
            identities: Some(identities),
        })
    }
}

/// Admit `emission`, the bytes `package` was emitted to (with the clock
/// selections of its temporal clauses, FR-050), and its dependency closure
/// through the I2 reader, and retain the successful read for evaluator use.
///
/// Refuses [`ImportViewRefusal::Emission`] for an emission that omits a node.
pub(crate) fn read_evaluation_emission<'package>(
    package: &'package CheckedPackage,
    emission: &Emission,
    identity: LibraryName,
    domain_packages: &fsl_semantics::model::intake::ModelPackageInput,
    limits: V2ReadLimits,
    emissions: &BTreeMap<LibraryName, Emission>,
    witnesses: impl EvaluationWitnessSupplier + 'package,
) -> Result<AdmittedPackageRead<'package>, ImportViewRefusal> {
    let mut held = BTreeMap::new();
    hold_closure(package, &mut held);
    let mut reader = ClosureReader {
        held,
        domain_packages,
        admitted: BTreeMap::new(),
        limits,
        emissions,
    };
    let read = reader.read_emitted(package, emission, identity.clone())?;
    let mut closure = reader.admitted;
    closure.insert(identity.clone(), Arc::clone(&read.admitted));
    let reader_nodes = reader_node_keys(&read.admitted).map_err(|_| ImportViewRefusal::Read {
        package: identity,
        refusal: Box::new(StageFailure::Fault(InternalFault::new(
            "FR-390",
            "admitted-reader-graph-has-structural-keys",
        ))),
    })?;
    let admitted_identity = LibraryName::of_package(&read.admitted);
    Ok(AdmittedPackageRead {
        source: package,
        emission: emission.clone(),
        witnesses: Box::new(witnesses),
        read,
        dependencies: AdmittedPackages(closure),
        reader_nodes,
        identity: admitted_identity,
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
    admitted: &'a CheckedPackageV2,
    emitted_bytes: usize,
    domain_packages: &'a ModelPackageInput,
    selections: &'a [TemporalClockSelection],
    limits: V2ReadLimits,
}

impl<'a> SourceRead<'a> {
    /// The borrow of `read`, which was read against `domain_packages` and
    /// whose bytes were emitted under `selections`.
    pub fn new(
        read: &'a AdmittedPackageRead<'_>,
        domain_packages: &'a ModelPackageInput,
        selections: &'a [TemporalClockSelection],
    ) -> Self {
        Self {
            source: read.source(),
            admitted: read.admitted(),
            emitted_bytes: read.canonical_bytes().len(),
            domain_packages,
            selections,
            limits: read.effective_limits(),
        }
    }

    /// The admitted package.
    pub fn admitted(&self) -> &'a CheckedPackageV2 {
        self.admitted
    }

    /// The admitted package, when emitting `package` under `selections` and
    /// `emit` and reading those bytes back would repeat this read: the same
    /// package, domain packages (by identity of the borrowed input) and clock
    /// selections, bytes within `fsl_package_base::internal::emit_limit_values(&emit).0` and the same `i2.*`
    /// limits. The native-join storage ceiling is not compared,
    /// since a node lookup performs no native join. `None` otherwise, and the
    /// caller reads its own, so each of its limits still applies.
    pub fn admitted_for(
        &self,
        package: &CheckedPackage,
        domain_packages: &ModelPackageInput,
        selections: &[TemporalClockSelection],
        emit: EmitLimits,
    ) -> Option<&'a CheckedPackageV2> {
        let asked = fsl_package_base::internal::read_limits_with_storage(
            emit.read_limits(),
            fsl_package_base::internal::read_limit_values(&self.limits).1,
        );
        let fits = u64::try_from(self.emitted_bytes)
            .is_ok_and(|bytes| bytes <= fsl_package_base::internal::emit_limit_values(&emit).0);
        (std::ptr::eq(self.source, package)
            && std::ptr::eq(self.domain_packages, domain_packages)
            && self.selections == selections
            && self.limits == asked
            && fits)
            .then_some(self.admitted)
    }
}

/// A successful I2 read retained with the package that emitted its bytes.
///
/// This is the only constructor path for a reader-backed evaluation view;
/// callers cannot pair an admitted IR graph with an unrelated FSL package.
pub struct AdmittedPackageRead<'package> {
    source: &'package CheckedPackage,
    emission: Emission,
    /// The supplier view creation asks for the identity witness, on the
    /// same native budget as the validation and projection that follow.
    witnesses: Box<dyn EvaluationWitnessSupplier + 'package>,
    read: V2Read,
    dependencies: AdmittedPackages,
    reader_nodes: std::collections::HashSet<NodeKey>,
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
    pub fn evaluation_view(
        &self,
    ) -> Result<
        crate::evaluation_view::AdmittedEvaluationView<'_>,
        crate::evaluation_view::ViewFailure,
    > {
        use crate::evaluation_view::ViewFailure;
        use crate::reader_protocol_projection::{project_package, PackageRefusal};
        let source_nodes: Vec<_> = self
            .source
            .checker_record()
            .semantic_graph()
            .nodes()
            .map(|node| node.key())
            .collect();
        if !fsl_semantics::check::node_keys_within(&source_nodes, &self.reader_nodes) {
            return Err(ViewFailure::ReaderSourceMismatch(InternalFault::new(
                "FR-390",
                "reader-evaluation-view-retains-source-nodes",
            )));
        }
        let limits = self.read.effective_limits;
        let mut budget = limits.native_join_budget();
        let fault = || {
            ViewFailure::Fault(InternalFault::new(
                "FR-390",
                "reader-selected-identities-are-admitted",
            ))
        };
        let exhausted = |native, budget: &filament_contract_model::NativeJoinBudget| match limits
            .native_join_limits()
            .refusal(native, budget)
        {
            Some(denial) => ViewFailure::Exhausted(Box::new(denial)),
            None => fault(),
        };
        let witness = |refusal: crate::bare::IdentityWitnessRefusal| {
            ViewFailure::Unsupported(Box::new(
                crate::reader_protocol_projection::UnsupportedView::witness(
                    self.emission.package().name(),
                    refusal.into(),
                ),
            ))
        };
        let supplied = match self.witnesses.supply(&self.read.admitted, &mut budget) {
            Ok(supplied) => supplied,
            Err(WitnessSupplyFailure::Exhausted(native)) => {
                return Err(exhausted(*native, &budget));
            }
            Err(WitnessSupplyFailure::Rows(rows)) => {
                return Err(match limits.native_join_limits().refusal(rows, &budget) {
                    Some(denial) => ViewFailure::Exhausted(Box::new(denial)),
                    None => fault(),
                });
            }
            Err(WitnessSupplyFailure::Fault) => return Err(fault()),
        };
        let Some(supplied) = &supplied.identities else {
            return Err(witness(crate::bare::IdentityWitnessRefusal::Missing));
        };
        let identities = supplied
            .validate_and_rebind(&self.read.admitted, &mut budget)
            .map_err(|refusal| {
                use filament_contract_model::ExactTypeProjectionErrorCode as Code;
                match refusal.code {
                    Code::ExhaustedWork | Code::ExhaustedStorage => exhausted(refusal, &budget),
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
        let mut held = BTreeMap::new();
        hold_closure(self.source, &mut held);
        let dependencies = held
            .iter()
            .map(|(identity, (_, linked))| {
                let admitted = self.dependencies.package(identity).ok_or_else(fault)?;
                let emission = linked.ok_or_else(fault)?;
                Ok((admitted, emission))
            })
            .collect::<Result<Vec<_>, ViewFailure>>()?;
        let slots = project_package(
            &self.read.admitted,
            &self.emission,
            self.emission.package().name(),
            self.slot_requests(),
            identities,
            &dependencies,
            &mut budget,
        )
        .map_err(|refusal| match refusal {
            PackageRefusal::Unsupported(view) => ViewFailure::Unsupported(Box::new(view)),
            PackageRefusal::Fault(fault) => ViewFailure::Fault(fault),
            PackageRefusal::Exhausted(native) => {
                match limits.native_join_limits().refusal(native, &budget) {
                    Some(denial) => ViewFailure::Exhausted(Box::new(denial)),
                    None => fault(),
                }
            }
        })?;
        Ok(crate::evaluation_view::AdmittedEvaluationView::reader(
            self, slots,
        ))
    }

    /// Every slot of every emitted protocol, as FR-383's site-name registry
    /// lists it, with its root, origin name and binders in local-slot order.
    /// The source package selects the slots and names their binders; their
    /// expressions come from the admitted graph alone.
    fn slot_requests(&self) -> Vec<crate::reader_protocol_projection::SlotRequest> {
        let graph = self.source.checker_record();
        let mut requests = Vec::new();
        let mut seen = BTreeSet::new();
        for protocol in graph.checked().protocols() {
            let Some(keys) = graph.checked().protocol_node_keys(protocol.name()) else {
                continue;
            };
            for body in crate::protocol_selection::slot_bodies(protocol) {
                let location = body.root().location();
                let (Some(origin), Some(root)) = (
                    crate::protocol_selection::slot_origin(body),
                    crate::protocol_selection::root_node(self.source, body),
                ) else {
                    continue;
                };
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
                            .map(|binder| binder.node().clone())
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
        requests
    }

    pub(crate) fn source_package(&self) -> &CheckedPackage {
        self.source
    }

    pub(crate) fn has_node(&self, node: &NodeKey) -> bool {
        self.reader_nodes.contains(node)
    }
}

fn reader_node_keys(
    package: &CheckedPackageV2,
) -> Result<std::collections::HashSet<NodeKey>, WireIdError> {
    let graph = wire_graph(package)?;
    package
        .resolved_graph()
        .nodes
        .iter()
        .map(|node| graph.key(&node.node_id))
        .collect()
}

/// The packages [`read_import_view`] calls have admitted, by library name:
/// one compile's reads share it, so each package of the closure is read
/// once.
#[derive(Debug, Default)]
pub struct AdmittedPackages(BTreeMap<LibraryName, Arc<CheckedPackageV2>>);

impl AdmittedPackages {
    /// Share an already authenticated library without re-reading or copying
    /// its graph. Handoff persistence retains this same acquisition.
    pub fn shared_package(&self, name: &LibraryName) -> Option<Arc<CheckedPackageV2>> {
        self.0.get(name).map(Arc::clone)
    }
    /// The package a [`read_import_view`] call admitted at `name`.
    pub fn package(&self, name: &LibraryName) -> Option<&CheckedPackageV2> {
        self.0.get(name).map(Arc::as_ref)
    }
}

/// Supply `evidence` with the admitted package of every entry of
/// `package`'s `dependency_selections`, each read as [`read_import_view`]
/// reads it under `limits`, with the supplied `domain_packages`: for a caller
/// that reads `package`'s own bytes itself.
pub(crate) fn supply_closure(
    package: &CheckedPackage,
    domain_packages: &fsl_semantics::model::intake::ModelPackageInput,
    limits: V2ReadLimits,
    emissions: &BTreeMap<LibraryName, Emission>,
    evidence: &mut CheckedPackageEvidence,
) -> Result<(), ImportViewRefusal> {
    let mut held = BTreeMap::new();
    hold_closure(package, &mut held);
    ClosureReader {
        held,
        domain_packages,
        admitted: BTreeMap::new(),
        limits,
        emissions,
    }
    .supply(package, evidence)
}

/// One library of a closure: its checked package, and the emission the
/// closure's root linked it at.
type HeldLibrary<'p> = (&'p CheckedPackage, Option<&'p Emission>);

/// Every library of `root`'s dependency closure, by recomputed library name,
/// as `root` linked it.
#[implements("FR-640-AC-17")]
fn hold_closure<'p>(root: &'p CheckedPackage, held: &mut BTreeMap<LibraryName, HeldLibrary<'p>>) {
    let mut pending = vec![root];
    while let Some(package) = pending.pop() {
        for (id, dependency) in package.dependencies() {
            let library = (&**dependency, root.dependency_emission(id));
            if held.insert(id.clone(), library).is_none() {
                pending.push(dependency);
            }
        }
    }
}

/// One [`read_import_view`] call's reads: each package of the closure is
/// admitted at most once.
struct ClosureReader<'p> {
    held: BTreeMap<LibraryName, HeldLibrary<'p>>,
    domain_packages: &'p fsl_semantics::model::intake::ModelPackageInput,
    admitted: BTreeMap<LibraryName, Arc<CheckedPackageV2>>,
    limits: V2ReadLimits,
    emissions: &'p BTreeMap<LibraryName, Emission>,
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
        read_checked_package_v2_at(
            emission.package().bytes(),
            identity.clone(),
            package.checker_record().source().clone(),
            self.limits,
            &evidence,
        )
        .map(Staged::into_value)
        .map_err(|refusal| ImportViewRefusal::Read {
            package: identity,
            refusal: Box::new(refusal),
        })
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
    fn admit_closure(&mut self, package: &CheckedPackage) -> Result<(), ImportViewRefusal> {
        // (library identity, whether its dependencies are queued)
        let mut pending: Vec<(LibraryName, bool)> = package
            .direct_dependency_selections()
            .rev()
            .map(|(identity, _)| (identity.clone(), false))
            .collect();
        while let Some((identity, expanded)) = pending.pop() {
            if self.admitted.contains_key(&identity) {
                continue;
            }
            let (held, _) =
                *self
                    .held
                    .get(&identity)
                    .ok_or_else(|| ImportViewRefusal::UnheldDependency {
                        identity: identity.clone(),
                    })?;
            if !expanded {
                pending.push((identity, true));
                for (dependency, _) in held.direct_dependency_selections().rev() {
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
            self.admitted.insert(identity, read.admitted);
        }
        Ok(())
    }
}
