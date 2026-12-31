// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-337-AC-5 and FR-338 Inputs: a clause's identity, resolved from the
//! package.
//!
//! A TP-1 clause's key contexts name its identity triple and its `over`
//! node. The triple is the `claim` occurrence of the clause's
//! `temporal`/`temporal_clause` node, and the `over` node is the
//! `value`/`parameter` node that clause node's body references. Neither
//! comes from a caller: [`ClauseIdentity::resolve`] emits the request's
//! package, reads the bytes back through the I2 reader and returns what
//! the I2 lookup ([`resolve_clause_root`]) finds there. A run that already
//! holds that strict read lends it ([`ClauseIdentity::resolve_for_run`]), and
//! the same lookup runs on it. A clause the package does not declare, or that
//! the lookup does not find, is `clause-root-unresolved`
//! ([`ClauseRootRefusal`]).

use filament_checked::model::hyper::CheckedHyperClause;
use filament_checked::model::state_graph::CheckedStateGraphClaim;
use filament_checked::model::temporal::CheckedTemporalClause;
use filament_checked::model::temporal::CheckedTemporalClauseNode;
use filament_contract_model::CheckedPackageV2;
use filament_exact::NodeKey;
use filament_exact::{Bounds, Cancel, CancelCause, Stop, StorageBudget};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::simulation::model::ModelSimulationRequest;
use fsl_foundation::diagnostic::StageFailure;
use fsl_package_base::{
    AnalysisEmission, CheckedPackage, EmissionIdentityKind, EmitRefusal, PackageProvision,
    TemporalClockSelection,
};
use fsl_package_base::{EmissionGraph, EmissionIdentity};
use fsl_package_read::source_read::{resolve_clause_root, AdmittedPackageRead, ClauseRootRead};
use fsl_package_read::{
    resolve_hyper_root, resolve_state_graph_root, AdmittedPackages, ClauseRootUnresolved,
    ImportViewRefusal,
};
use fsl_semantics::library::LibraryName;
use ix_trace_rs::implements;

/// Producer operation for a fresh read of the source package. It supplies
/// emission evidence only. The lookup binds and reads that evidence itself.
pub type ProvidePackage = fn(
    &CheckedPackage,
    &[TemporalClockSelection],
    fsl_package_base::EmitLimits,
    &Cancel,
) -> Result<PackageProvision, ImportViewRefusal>;

/// The `claim` occurrence of a checked clause `node`: its node id and claim
/// origin (ADR-013 O-07).
pub fn node_occurrence(node: &CheckedTemporalClauseNode) -> OccurrenceKey {
    OccurrenceKey::new(node.identity().clone(), node.claim().clone())
}

/// A clause's identity in its package: the checked occurrence and the node of
/// its `over` parameter, `None` for a clause with no `over`.
///
/// Only this module's lookups make one: a request cannot name it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClauseIdentity {
    occurrence: OccurrenceKey,
    over: Option<NodeKey>,
    captures: Vec<Option<NodeKey>>,
}

impl ClauseIdentity {
    /// The clause's O-07 occurrence: node, role and ordinal.
    pub fn occurrence(&self) -> &OccurrenceKey {
        &self.occurrence
    }

    /// The `over` parameter's checked node.
    pub fn over(&self) -> Option<NodeKey> {
        self.over.clone()
    }

    /// The actual reachable capture parameter identities, in source order.
    pub fn captures(&self) -> &[Option<NodeKey>] {
        &self.captures
    }

    /// FR-940: the identity of the package-form `clause` in the admitted
    /// package of the package route, read from its own bytes: the clause's
    /// `temporal_clause_names` row names its node and claim occurrence, and
    /// the I2 lookup resolves that root as [`Self::resolve`] resolves the
    /// source package's read-back.
    ///
    /// # Errors
    ///
    /// [`ClauseRootRefusal::Undeclared`] when no single name row names the
    /// clause; as [`Self::resolve`] when the lookup does not find its root.
    pub fn of_admitted(
        package: &fsl_package_read::BarePackage<'_>,
        clause: &filament_checked::model::temporal::CheckedTemporalClause,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, ClauseRootRefusal> {
        let package = package.package();
        let undeclared = || ClauseRootRefusal::Undeclared {
            name: clause.name().to_owned(),
        };
        let mut row = None;
        for candidate in package.temporal_clause_names().unwrap_or_default() {
            bounds.poll()?;
            if &*candidate.name == clause.name() {
                if row.is_some() {
                    return Err(undeclared());
                }
                row = Some(candidate);
            }
        }
        let row = row.ok_or_else(undeclared)?;
        let key = fsl_package_read::checked_views::temporal_subject(
            package,
            &row.declaration,
            bounds,
            storage,
        )?
        .ok()
        .map(|view| view.declaration_key(bounds, storage))
        .transpose()?
        .flatten()
        .ok_or_else(undeclared)?;
        let role = filament_exact::Role::construct("claim".to_owned(), bounds, storage)?;
        let triple =
            OccurrenceKey::new(key, filament_exact::Origin::construct(role, row.occurrence));
        let root = resolve_clause_root(package, &triple, bounds, storage)??;
        Ok(Self {
            occurrence: root.occurrence().clone(),
            over: root.over().cloned(),
            captures: root.captures().to_vec(),
        })
    }

    /// The identity of `clause` in `package`, read from the package's
    /// emitted `filament.checked-package/v2` bytes through the I2 lookup.
    /// `domain_packages` is FR-056's package input the read checks the
    /// package's model selections against. The emission does not run S3, so
    /// `package` was checked with the same `temporal_clock_selections`
    /// (`PackageDeclarations::with_clock_units`): a `duration` window in a
    /// unit other than the clock unit is converted there (FR-337
    /// "Aggregate formula emission"), and a package checked without them
    /// refuses at emission with `InvalidTemporalClockValue`.
    ///
    /// # Errors
    ///
    /// [`ClauseRootRefusal`] when `package` does not declare `clause`, does
    /// not emit or read back, or the lookup does not find the clause's root;
    /// or `bounds` stopped the emission, read or lookup.
    #[implements("FR-337-AC-5")]
    pub fn resolve(
        provide: ProvidePackage,
        package: &CheckedPackage,
        domain_packages: &fsl_semantics::model::intake::ModelPackageInput,
        clause: &CheckedTemporalClause,
        temporal_clock_selections: &[TemporalClockSelection],
        (bounds, storage): (&Bounds, &StorageBudget),
        emit: fsl_package_base::EmitLimits,
    ) -> Result<Self, ClauseRootRefusal> {
        Self::resolve_reading(
            package,
            clause,
            temporal_clock_selections,
            bounds,
            storage,
            || {
                read_back(
                    provide,
                    package,
                    domain_packages,
                    temporal_clock_selections,
                    bounds,
                    storage,
                    emit,
                )
            },
        )
    }

    /// [`Self::resolve`] over `read`, a strict read of `package`'s own
    /// emission that the caller holds, in place of a second emission and read.
    ///
    /// # Errors
    ///
    /// [`ClauseRootRefusal`] when `package` does not declare `clause`, or the
    /// lookup does not find the clause's root.
    #[implements("FR-337-AC-5")]
    pub fn resolve_in(
        package: &CheckedPackage,
        read: &AdmittedPackageRead<'_>,
        clause: &CheckedTemporalClause,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, ClauseRootRefusal> {
        Self::resolve_reading(package, clause, &[], bounds, storage, || {
            if !std::ptr::eq(read.source(), package) {
                return Err(ClauseRootRefusal::Package(
                    "the strict read belongs to a different source package".to_owned(),
                ));
            }
            Ok(IdentityRead::Held(read.root_lookup()))
        })
    }

    /// The identity for a run over `simulation`: [`Self::resolve_in`] over the
    /// run's strict read when emitting under `temporal_clock_selections` and
    /// the run's limits would repeat it, else [`Self::resolve`].
    ///
    /// # Errors
    ///
    /// As [`Self::resolve`].
    #[implements("FR-621-AC-31")]
    pub fn resolve_for_run(
        provide: ProvidePackage,
        simulation: &ModelSimulationRequest<'_>,
        package: &CheckedPackage,
        clause: &CheckedTemporalClause,
        temporal_clock_selections: &[TemporalClockSelection],
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, ClauseRootRefusal> {
        Self::resolve_reading(
            package,
            clause,
            temporal_clock_selections,
            bounds,
            storage,
            || {
                read_for_run(
                    provide,
                    simulation,
                    package,
                    temporal_clock_selections,
                    bounds,
                    storage,
                )
            },
        )
    }

    #[implements("FR-621-AC-31")]
    fn resolve_reading<'a>(
        package: &CheckedPackage,
        clause: &CheckedTemporalClause,
        selections: &[TemporalClockSelection],
        bounds: &Bounds,
        storage: &StorageBudget,
        read: impl FnOnce() -> Result<IdentityRead<'a>, ClauseRootRefusal>,
    ) -> Result<Self, ClauseRootRefusal> {
        let mut found = None;
        for candidate in package.checked().temporal_clauses() {
            bounds.poll()?;
            if candidate.clause() == clause {
                found = Some(candidate);
                break;
            }
        }
        let node = found.ok_or_else(|| ClauseRootRefusal::Undeclared {
            name: clause.name().to_owned(),
        })?;
        let facts = package
            .checker_record()
            .temporal_clause_facts_of(node)
            .ok_or_else(|| ClauseRootRefusal::Undeclared {
                name: clause.name().to_owned(),
            })?;
        let triple = node_occurrence(node);
        // FR-1000's pending reference-literal node lowers to a typed literal
        // leaf which the current I2 expression vocabulary cannot admit yet.
        // This identity and `over` are already in the immutable S3-checked
        // package, so resolve them directly when this clause contains that
        // node instead of round-tripping a representation I2 cannot express.
        if temporal_clause_has_reference_literal(package.checker_record(), node, bounds)? {
            return Ok(Self {
                occurrence: triple,
                over: Some(node.over().clone()),
                captures: facts
                    .capture_parameters()
                    .iter()
                    .cloned()
                    .map(Some)
                    .collect(),
            });
        }
        let read = read()?;
        let root = match read.lookup(EmissionIdentityKind::Temporal, &triple)? {
            RootLookup::Retained(identity) => {
                return Ok(Self {
                    over: Some(fsl_package_read::source_read::retained_temporal_over(
                        package, node, &triple, identity, selections, bounds, storage,
                    )??),
                    occurrence: triple,
                    captures: facts
                        .capture_parameters()
                        .iter()
                        .cloned()
                        .map(Some)
                        .collect(),
                })
            }
            RootLookup::Admitted {
                owner: Some(read), ..
            } => read.clause_root(&triple, bounds)??,
            RootLookup::Admitted {
                package,
                owner: None,
            } => resolve_clause_root(package, &triple, bounds, storage)??,
        };
        Ok(Self {
            occurrence: root.occurrence().clone(),
            over: root.over().cloned(),
            captures: root.captures().to_vec(),
        })
    }
}

/// The strict read a root lookup runs on.
enum IdentityRead<'a> {
    /// One the caller holds.
    Held(ClauseRootRead<'a>),
    /// This lookup's own read-back, with the library name it is recorded under.
    Own(AdmittedPackages, LibraryName),
    /// Final emitted declaration identity only, never an admitted view.
    Retained(Box<EmissionGraph>),
}

enum RootLookup<'a> {
    Admitted {
        package: &'a CheckedPackageV2,
        owner: Option<ClauseRootRead<'a>>,
    },
    Retained(&'a EmissionIdentity),
}

impl IdentityRead<'_> {
    #[implements("FR-621-AC-31")]
    fn lookup(
        &self,
        kind: EmissionIdentityKind,
        occurrence: &OccurrenceKey,
    ) -> Result<RootLookup<'_>, ClauseRootRefusal> {
        match self {
            Self::Held(read) => Ok(RootLookup::Admitted {
                package: read.admitted(),
                owner: Some(*read),
            }),
            Self::Own(admitted, library) => admitted
                .package(library)
                .map(|package| RootLookup::Admitted {
                    package,
                    owner: None,
                })
                .ok_or_else(|| {
                    ClauseRootRefusal::Package("the read recorded no package".to_owned())
                }),
            Self::Retained(graph) => {
                let identity = graph
                    .identity(kind, occurrence)
                    .map_err(|refusal| ClauseRootRefusal::Package(refusal.to_string()))?
                    .ok_or_else(|| ClauseRootUnresolved {
                        root: occurrence.clone(),
                    })?;
                Ok(RootLookup::Retained(identity))
            }
        }
    }
}

/// The read of a run over `simulation`: the run's held read where it stands
/// for this one, else a read-back of `package`. A cancelled handle stops
/// either, as the emission's first poll does.
#[implements("FR-621-AC-31")]
fn read_for_run<'a>(
    provide: ProvidePackage,
    simulation: &ModelSimulationRequest<'a>,
    package: &CheckedPackage,
    temporal_clock_selections: &[TemporalClockSelection],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<IdentityRead<'a>, ClauseRootRefusal> {
    let held = simulation.input.source_read.and_then(|read| {
        read.read_for(
            package,
            simulation.packages,
            temporal_clock_selections,
            simulation.limits.emit,
        )
    });
    let Some(held) = held else {
        return read_back(
            provide,
            package,
            simulation.packages,
            temporal_clock_selections,
            bounds,
            storage,
            simulation.limits.emit,
        );
    };
    bounds.poll()?;
    Ok(IdentityRead::Held(held))
}

/// `package` emitted and read back under the caller's execution resources.
#[implements("FR-621-AC-31")]
fn read_back<'a>(
    provide: ProvidePackage,
    package: &CheckedPackage,
    domain_packages: &fsl_semantics::model::intake::ModelPackageInput,
    temporal_clock_selections: &[TemporalClockSelection],
    bounds: &Bounds,
    storage: &StorageBudget,
    emit: fsl_package_base::EmitLimits,
) -> Result<IdentityRead<'a>, ClauseRootRefusal> {
    // Only request emission after the declaration and held-read checks.
    let provision = provide(package, temporal_clock_selections, emit, bounds.cancel())
        .map_err(import_refusal)?;
    let emission = match provision.emission {
        AnalysisEmission::Complete(emission) => emission,
        AnalysisEmission::GraphOnly { graph, .. } => {
            return Ok(IdentityRead::Retained(Box::new(graph)))
        }
        AnalysisEmission::Refused(EmitRefusal::Cancelled { cause }) => {
            return Err(ClauseRootRefusal::Cancelled(cause))
        }
        AnalysisEmission::Refused(EmitRefusal::Stopped(stop)) => {
            return Err(ClauseRootRefusal::Stopped(*stop))
        }
        AnalysisEmission::Refused(other) => return Err(ClauseRootRefusal::emission(&other)),
    };
    if emission.package().name() != package.checker_record().checked().package_name() {
        return Err(PackageProvisionBindingRefusal::PackageName.into());
    }
    let library = LibraryName::new(emission.package().name())
        .map_err(|refusal| ClauseRootRefusal::Package(format!("{refusal:?}")))?;
    let mut admitted = AdmittedPackages::default();
    if !emission.omitted().is_empty() {
        return Err(import_refusal(ImportViewRefusal::Emission {
            package: library,
            refusal: None,
        }));
    }
    fsl_package_read::read_import_view(
        emission.package(),
        package.checker_record().source().clone(),
        library.clone(),
        domain_packages,
        &mut admitted,
        emit.read_limits(),
        &provision.closure,
        bounds,
        storage,
    )
    .map_err(import_refusal)?;
    Ok(IdentityRead::Own(admitted, library))
}

#[implements("FR-621-AC-31")]
fn import_refusal(refusal: ImportViewRefusal) -> ClauseRootRefusal {
    match refusal {
        ImportViewRefusal::Read { refusal, .. } => match *refusal {
            StageFailure::Limit(limit) | StageFailure::LimitWithPayload(limit, _) => {
                ClauseRootRefusal::Limit(limit)
            }
            StageFailure::Cancelled(cause) => ClauseRootRefusal::Cancelled(cause),
            StageFailure::Stopped(stop) => ClauseRootRefusal::Stopped(stop),
            other => ClauseRootRefusal::Package(format!("{other:?}")),
        },
        other => ClauseRootRefusal::Package(format!("{other:?}")),
    }
}

/// A state-graph claim's identity in its package: the checked occurrence and
/// the node of its `over` parameter, `None` for a claim with no `over`
/// (FR-410 "Behavior").
///
/// Only this module's lookups make one: a request cannot name it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StateGraphIdentity {
    occurrence: OccurrenceKey,
    over: Option<NodeKey>,
}

impl StateGraphIdentity {
    /// The claim's O-07 occurrence: node, role and ordinal.
    pub fn occurrence(&self) -> &OccurrenceKey {
        &self.occurrence
    }

    /// The `over` parameter's checked node.
    pub fn over(&self) -> Option<NodeKey> {
        self.over.clone()
    }

    /// The identity of `claim` in `package`, read from the package's emitted
    /// `filament.checked-package/v2` bytes through the I2 state-graph lookup.
    ///
    /// # Errors
    ///
    /// [`ClauseRootRefusal`] when `claim` carries no occurrence, the package
    /// does not emit or read back, or the lookup does not find the claim's
    /// triple; or `bounds` stopped the emission, read or lookup.
    pub fn resolve(
        provide: ProvidePackage,
        package: &CheckedPackage,
        domain_packages: &fsl_semantics::model::intake::ModelPackageInput,
        claim: &CheckedStateGraphClaim,
        temporal_clock_selections: &[TemporalClockSelection],
        (bounds, storage): (&Bounds, &StorageBudget),
        emit: fsl_package_base::EmitLimits,
    ) -> Result<Self, ClauseRootRefusal> {
        Self::resolve_reading(claim, bounds, storage, || {
            read_back(
                provide,
                package,
                domain_packages,
                temporal_clock_selections,
                bounds,
                storage,
                emit,
            )
        })
    }

    /// [`Self::resolve`] over `read`, a strict read of the declaring package's
    /// own emission that the caller holds.
    ///
    /// # Errors
    ///
    /// [`ClauseRootRefusal`] when `claim` carries no occurrence, or the lookup
    /// does not find the claim's triple.
    #[implements("FR-410-AC-3")]
    pub fn resolve_in(
        read: &AdmittedPackageRead<'_>,
        claim: &CheckedStateGraphClaim,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, ClauseRootRefusal> {
        Self::resolve_reading(claim, bounds, storage, || {
            Ok(IdentityRead::Held(read.root_lookup()))
        })
    }

    /// The identity for a run over `simulation`, as
    /// [`ClauseIdentity::resolve_for_run`].
    ///
    /// # Errors
    ///
    /// As [`Self::resolve`].
    pub fn resolve_for_run(
        provide: ProvidePackage,
        simulation: &ModelSimulationRequest<'_>,
        package: &CheckedPackage,
        claim: &CheckedStateGraphClaim,
        temporal_clock_selections: &[TemporalClockSelection],
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, ClauseRootRefusal> {
        Self::resolve_reading(claim, bounds, storage, || {
            read_for_run(
                provide,
                simulation,
                package,
                temporal_clock_selections,
                bounds,
                storage,
            )
        })
    }

    #[implements("FR-621-AC-31")]
    fn resolve_reading<'a>(
        claim: &CheckedStateGraphClaim,
        bounds: &Bounds,
        storage: &StorageBudget,
        read: impl FnOnce() -> Result<IdentityRead<'a>, ClauseRootRefusal>,
    ) -> Result<Self, ClauseRootRefusal> {
        let triple = claim
            .occurrence()
            .ok_or_else(|| ClauseRootRefusal::Undeclared {
                name: claim.name().to_owned(),
            })?;
        let read = read()?;
        let root = match read.lookup(EmissionIdentityKind::StateGraph, triple)? {
            RootLookup::Retained(identity) => {
                return Ok(Self {
                    occurrence: triple.clone(),
                    over: identity.over().cloned(),
                })
            }
            RootLookup::Admitted { package, .. } => {
                resolve_state_graph_root(package, triple, bounds, storage)?
                    .map_err(|fault| ClauseRootRefusal::Package(format!("{fault:?}")))??
            }
        };
        Ok(Self {
            occurrence: root.occurrence().clone(),
            over: root.over().cloned(),
        })
    }
}

/// An HP-5 clause's identity in its package, resolved through FR-488's I2
/// hyper-root lookup. A replay request cannot supply this identity.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClauseHyperIdentity {
    occurrence: OccurrenceKey,
}

impl ClauseHyperIdentity {
    /// The checked `claim` occurrence of the hyper clause.
    pub fn occurrence(&self) -> &OccurrenceKey {
        &self.occurrence
    }

    /// Resolve the assembled hyper clause through the emitted package's I2
    /// reader and FR-488's hyper-root lookup.
    ///
    /// # Errors
    ///
    /// [`ClauseRootRefusal`] when the package does not assemble and read back
    /// the clause's claim root, or when `bounds` stops the emission, read or lookup.
    pub fn resolve(
        provide: ProvidePackage,
        package: &CheckedPackage,
        domain_packages: &fsl_semantics::model::intake::ModelPackageInput,
        clause: &CheckedHyperClause,
        temporal_clock_selections: &[TemporalClockSelection],
        (bounds, storage): (&Bounds, &StorageBudget),
        emit: fsl_package_base::EmitLimits,
    ) -> Result<Self, ClauseRootRefusal> {
        Self::resolve_reading(package, clause, bounds, storage, || {
            read_back(
                provide,
                package,
                domain_packages,
                temporal_clock_selections,
                bounds,
                storage,
                emit,
            )
        })
    }

    /// [`Self::resolve`] over `read`, a strict read of `package`'s own
    /// emission that the caller holds.
    ///
    /// # Errors
    ///
    /// [`ClauseRootRefusal`] when `package` does not assemble the clause, or
    /// `read` does not hold its claim root.
    #[implements("FR-488-AC-14")]
    pub fn resolve_in(
        package: &CheckedPackage,
        read: &AdmittedPackageRead<'_>,
        clause: &CheckedHyperClause,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, ClauseRootRefusal> {
        Self::resolve_reading(package, clause, bounds, storage, || {
            Ok(IdentityRead::Held(read.root_lookup()))
        })
    }

    #[implements("FR-621-AC-31")]
    fn resolve_reading<'a>(
        package: &CheckedPackage,
        clause: &CheckedHyperClause,
        bounds: &Bounds,
        storage: &StorageBudget,
        read: impl FnOnce() -> Result<IdentityRead<'a>, ClauseRootRefusal>,
    ) -> Result<Self, ClauseRootRefusal> {
        let mut found = None;
        for candidate in package.checked().hyper_clauses() {
            bounds.poll()?;
            if candidate.name() == clause.name() && candidate.occurrence() == clause.occurrence() {
                found = Some(candidate);
                break;
            }
        }
        let assembled = found.ok_or_else(|| ClauseRootRefusal::Undeclared {
            name: clause.name().to_owned(),
        })?;
        let occurrence =
            assembled
                .occurrence()
                .cloned()
                .ok_or_else(|| ClauseRootRefusal::Undeclared {
                    name: clause.name().to_owned(),
                })?;
        // As for temporal clauses above, keep a hyper clause's pending
        // reference literal in its checked representation. The checked
        // assembled occurrence is package-owned and does not come from the
        // replay request.
        if hyper_clause_has_reference_literal(package.checker_record(), clause, bounds)? {
            return Ok(Self { occurrence });
        }
        let read = read()?;
        let root = match read.lookup(EmissionIdentityKind::Hyper, &occurrence)? {
            RootLookup::Retained(_) => return Ok(Self { occurrence }),
            RootLookup::Admitted { package, .. } => {
                resolve_hyper_root(package, &occurrence, bounds, storage)?
                    .map_err(|fault| ClauseRootRefusal::Package(format!("{fault:?}")))?
            }
        };
        if root.occurrence() != &occurrence {
            return Err(ClauseRootRefusal::Package(
                "the I2 hyper root changed the checked occurrence".to_owned(),
            ));
        }
        Ok(Self { occurrence })
    }
}

fn node_has_reference_literal(
    graph: &fsl_semantics::check::SourceCheckedGraph,
    root: filament_checked::CheckedNode<'_>,
    bounds: &Bounds,
) -> Result<bool, Stop> {
    let mut visited_functions = std::collections::BTreeSet::new();
    let mut pending = vec![root];
    while let Some(node) = pending.pop() {
        bounds.poll()?;
        if let filament_checked::NodeKind::Call { function, .. } = node.kind() {
            if visited_functions.insert(*function) {
                if let Some(function) = graph.checked().functions().function_state(*function) {
                    pending.push(function.body());
                }
            }
        }
        if matches!(
            node.kind(),
            filament_checked::NodeKind::ReferenceLiteral { .. }
        ) {
            return Ok(true);
        }
        for child in node.children() {
            bounds.poll()?;
            pending.push(child);
        }
    }
    Ok(false)
}

fn temporal_clause_has_reference_literal(
    graph: &fsl_semantics::check::SourceCheckedGraph,
    node: &filament_checked::model::temporal::CheckedTemporalClauseNode,
    bounds: &Bounds,
) -> Result<bool, Stop> {
    let clause = node.clause();
    let formula = clause.formula();
    let mut atom_has_literal = false;
    for index in 0..formula.nodes().len() {
        bounds.poll()?;
        let Some(atom) = formula.node_id(index) else {
            continue;
        };
        let body_has_literal = node.conditions()
            .get(&atom.index())
            .map(|(body, slots)| (body.root(), *slots))
            .map(|(root, _)| node_has_reference_literal(graph, root, bounds))
            .transpose()?
            .unwrap_or(false);
        let aggregate_has_literal = if body_has_literal {
            false
        } else if let Some(conditions) = node
            .aggregates()
            .get(&atom.index())
            .map(|aggregate| aggregate.read())
        {
            let conditions = [conditions.value, conditions.filter, conditions.predicate]
                .into_iter()
                .flatten()
                .chain([conditions.threshold]);
            let mut found = false;
            for (root, _) in conditions {
                bounds.poll()?;
                if node_has_reference_literal(graph, root, bounds)? {
                    found = true;
                    break;
                }
            }
            found
        } else {
            false
        };
        atom_has_literal = body_has_literal || aggregate_has_literal;
        if atom_has_literal {
            break;
        }
    }
    if atom_has_literal {
        return Ok(true);
    }
    if let Some((root, _)) = node.guard() {
        if node_has_reference_literal(graph, root.root(), bounds)? {
            return Ok(true);
        }
    }
    for index in 0..clause.captures().len() {
        bounds.poll()?;
        let Some((body, _)) = node.captures().get(index) else {
            continue;
        };
        if node_has_reference_literal(graph, body.root(), bounds)? {
            return Ok(true);
        }
    }
    Ok(false)
}

fn hyper_clause_has_reference_literal(
    graph: &fsl_semantics::check::SourceCheckedGraph,
    clause: &CheckedHyperClause,
    bounds: &Bounds,
) -> Result<bool, Stop> {
    for index in 0..clause.formula().nodes().len() {
        bounds.poll()?;
        let Some(atom) = clause.formula().node_id(index) else {
            continue;
        };
        if let Some(condition) = clause.condition(atom) {
            if node_has_reference_literal(graph, condition.body().root(), bounds)? {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

/// `clause-root-unresolved` (FR-337 "Behavior", FR-338): the request's
/// package gives the clause no root, so the request is at fault and no key
/// context exists.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ClauseRootRefusal {
    /// The package declares no clause equal to the request's.
    #[error("clause-root-unresolved: the package declares no clause {name}")]
    Undeclared {
        /// The request's clause name.
        name: String,
    },
    /// The I2 lookup does not find the clause's triple in the emitted
    /// package.
    #[error("clause-root-unresolved: {0}")]
    Unresolved(#[from] ClauseRootUnresolved),
    /// The package did not emit or did not read back, so it has no root to
    /// look up.
    #[error("clause-root-unresolved: the package did not emit or read: {0}")]
    Package(String),
    /// The emission reached a caller limit (`emit.*`), kept as the emitter's
    /// own refusal so the item settles as that limit does (FR-255).
    #[error("{0}")]
    EmitLimit(Box<EmitRefusal>),
    /// The offered bytes did not name the package whose claim is checked.
    #[error("the package provision did not match the checked package: {0}")]
    Provision(#[from] PackageProvisionBindingRefusal),
    /// A source-package check did not receive the producer's byte evidence.
    #[error("the source package has no package provision")]
    MissingProvision,
    /// The I2 read of the emitted package reached a caller limit (`i2.*`);
    /// the limit names its setting, bound and the count reached (FR-255).
    #[error("{0}")]
    Limit(fsl_foundation::diagnostic::LimitExceeded),
    /// The handle stopped the emission.
    #[error("the emission was cancelled: {0:?}")]
    Cancelled(CancelCause),
    /// The kernel stop the emission, read or lookup raised: a stop is the
    /// caller's, never a verdict.
    #[error("the clause-root lookup stopped")]
    Stopped(Stop),
}

impl ClauseRootRefusal {
    /// The refusal of a lookup whose package emission was refused: a stop or
    /// a cancellation stays itself, a caller limit stays that refusal
    /// (FR-255), and every other refusal is the package's.
    #[must_use]
    #[implements("FR-255-AC-1")]
    pub fn emission(refusal: &EmitRefusal) -> Self {
        match refusal {
            EmitRefusal::Stopped(stop) => Self::Stopped((**stop).clone()),
            EmitRefusal::Cancelled { cause } => Self::Cancelled(*cause),
            other if other.limit().is_some() => Self::EmitLimit(Box::new(other.clone())),
            other => Self::Package(other.to_string()),
        }
    }
}

/// Why a complete package provision could not be bound to the checked source.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum PackageProvisionBindingRefusal {
    /// The bytes name a different package.
    #[error("package-name-mismatch")]
    PackageName,
    /// The bytes' admitted source map did not support the named artifact.
    #[error("artifact-identity-mismatch")]
    ArtifactIdentity,
}

use filament_checked::key::DeclarationKey;
use std::collections::{BTreeMap, BTreeSet};

/// Internal operations on `SubjectIdentity` used by higher replay layers.
#[doc(hidden)]
pub trait SubjectIdentityExt: Sized {
    /// The initial states' authority and identity labels.
    fn initial_labels(&self) -> &BTreeSet<(String, String)>;
    /// Every population's universe, in listed key order.
    fn universes(&self) -> &BTreeMap<DeclarationKey, Vec<String>>;
    /// The identities of the selected domain packages.
    fn packages(&self) -> &BTreeSet<String>;
}

impl From<Stop> for ClauseRootRefusal {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::{Needed, PhysicalStop, StorageClass};
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-286-AC-5")]
    fn a_stopped_emission_is_the_stop_and_never_a_package_defect() {
        let stop = Stop::Physical(PhysicalStop::WorkspaceLimit {
            class: StorageClass::Builder,
            bound: 4,
            requested: Needed::Exact(5),
        });
        assert_eq!(
            ClauseRootRefusal::emission(&EmitRefusal::Stopped(Box::new(stop.clone()))),
            ClauseRootRefusal::Stopped(stop)
        );
        assert_eq!(
            ClauseRootRefusal::emission(&EmitRefusal::Cancelled {
                cause: CancelCause::Deadline
            }),
            ClauseRootRefusal::Cancelled(CancelCause::Deadline)
        );
    }

    #[test]
    #[trace("FR-621-AC-31")]
    fn import_read_preserves_cancellation_and_the_raw_kernel_stop() {
        let package = LibraryName::new("test/identity").expect("a valid library identity");
        let cause = CancelCause::Deadline;
        let cancellation = ImportViewRefusal::Read {
            package: package.clone(),
            refusal: Box::new(StageFailure::<fsl_package_base::V2ReadRefusal>::Cancelled(
                cause,
            )),
        };
        assert_eq!(
            import_refusal(cancellation),
            ClauseRootRefusal::Cancelled(cause)
        );

        let stop = Stop::Physical(PhysicalStop::WorkspaceLimit {
            class: StorageClass::Builder,
            bound: 4,
            requested: Needed::Exact(5),
        });
        let stopped = ImportViewRefusal::Read {
            package,
            refusal: Box::new(StageFailure::<fsl_package_base::V2ReadRefusal>::Stopped(
                stop.clone(),
            )),
        };
        assert_eq!(import_refusal(stopped), ClauseRootRefusal::Stopped(stop));
    }
}
