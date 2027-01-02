// SPDX-License-Identifier: AGPL-3.0-or-later
//! Read the ordered TL cells of a checked clause through its C4 owner.

use filament_checked::model::temporal::{
    Activation, BinaryTemporal, CheckedFormula, CheckedInterval, CheckedTemporalClause,
    FormulaNode, FormulaNodeId, TemporalProfile, UnaryTemporal,
};
use filament_exact::{Stop, Value};
use filament_semantic_value::bound::TemporalUpper;
use fsl_eval::context::EvalContext;
use fsl_eval::model_subject::{
    AtomStop, C4MaterializedPosition, C4MaterializedRead, ModelInstance, ModelLetters,
};
use fsl_eval::simulation::model::{
    BorrowedPredicateError, BorrowedPredicateReader, BoundAtomReader, BoundPredicateReader,
    ClauseOutcome, PredicateReading, PreparedClauseLetters,
};
use fsl_eval::simulation::runtime_contract::ObservationContext;
use fsl_eval::temporal::{AtomReading, CaptureReading};
use ix_trace_rs::implements;
use tl_mltl::discrete::{
    AtomAnswer, AtomCell, ExecutionHost, ExecutionRegistryIdentity, HostStop, PlanPreparationError,
    PreparationLimits, PreparedPlan, StorageReservation, TemporalAtoms, TemporalCompileError,
    TemporalError, TemporalProgram, TemporalPullLoopAdmission, TemporalPullLoopScope,
    TemporalReadError, TemporalTransition,
};
use tl_mltl::AtomCellKey;
use tl_syntax::formula::discrete::{
    AtomSlotIdentity, DiscreteAtomSlot, DiscreteExtent, DiscreteGraphInput, DiscreteInterval,
    DiscreteNode, DiscreteNodeKind, DiscreteProfile, PreparedFormulaIdentity,
    PreparedSubformulaIdentity, DISCRETE_GRAPH_V1,
};

/// A failure to bind or read a TL cell from an authenticated model position.
#[derive(Debug, thiserror::Error)]
pub enum TemporalRowError {
    /// The property requires a specialized, nondiscrete observation route.
    #[error("the TL row adapter cannot read this temporal profile: {0:?}")]
    Profile(TemporalProfile),
    /// An aggregate requires a history reader beyond the row atom interface.
    #[error("the TL row adapter cannot read aggregate atom {0:?}")]
    Aggregate(FormulaNodeId),
    /// An operator requires an exact timed interval.
    #[error("the TL row adapter cannot read an exact timed interval")]
    TimedInterval,
    /// An arena index or TL read index did not resolve.
    #[error("the checked formula or TL slot index is out of range")]
    Index,
    /// The checked formula exceeds the caller's graph admission limits.
    #[error("the checked formula exceeds the temporal graph limit of {limit} {kind}")]
    GraphLimit {
        /// Kind of bounded graph input.
        kind: &'static str,
        /// Original limit.
        limit: u64,
    },
    /// TL rejected the prepared graph or its bounds.
    #[error("cannot prepare the checked TL graph: {0:?}")]
    Prepare(PlanPreparationError<()>),
    /// Preparation stopped under the original caller's bounds or storage.
    #[error("temporal graph preparation stopped: {0:?}")]
    Stopped(Stop),
    /// TL could not compile the prepared property.
    #[error("cannot compile the prepared TL property: {0:?}")]
    Compile(TemporalCompileError),
    /// Storage for the ordered mapping or observation could not be obtained.
    #[error("cannot allocate the ordered temporal atoms: {0}")]
    Allocation(#[from] std::collections::TryReserveError),
    /// The caller supplied an observation or binding that C4 could not authenticate.
    #[error("cannot authenticate the temporal position: {0}")]
    Observation(#[source] BorrowedPredicateError),
    /// C4 stopped while reading the checked activation guard.
    #[error("cannot read the temporal activation guard: {0}")]
    Activation(#[source] BorrowedPredicateError),
    /// C4 stopped while initializing the captures of an activation.
    #[error("cannot initialize temporal captures: {0}")]
    Captures(#[source] BorrowedPredicateError),
    /// C4 refused to read the authenticated position or checked expression.
    #[error("cannot read checked temporal atom {atom:?}: {source}")]
    Read {
        /// Checked atom that could not be read.
        atom: FormulaNodeId,
        /// Original C4 failure.
        source: BorrowedPredicateError,
    },
    /// C4 reported semantic incompleteness rather than a refusal or verdict.
    #[error("checked temporal atom {atom:?} has an incomplete reading")]
    Incomplete {
        /// Checked atom with the incomplete reading.
        atom: FormulaNodeId,
        /// Original C4 outcome.
        outcome: std::sync::Arc<ClauseOutcome>,
    },
    /// A valid C4 read produced an undefined or refused Boolean result.
    #[error("checked temporal atom {atom:?} has no Boolean reading")]
    NonBoolean {
        /// Checked atom with the non-Boolean reading.
        atom: FormulaNodeId,
        /// Original typed reading, including its witness or refusal.
        reading: PredicateReading,
    },
    /// A requested cell does not belong to the prepared occurrence and scoped visit.
    #[error("the TL atom demand is outside this visit: {0:?}")]
    Demand(AtomCellKey),
    /// TL reported a blocked slot without a source diagnostic.
    #[error("a blocked TL visit has no original atom diagnostic: {0:?}")]
    UnmatchedBlock(AtomCellKey),
    /// The prepared TL program could not progress.
    #[error("the prepared TL program refused progression: {0:?}")]
    Progress(TemporalError),
}

/// The reads requested by the product's policy for one visit.
#[derive(Clone, Copy)]
pub enum TemporalPositionRead<'a> {
    /// Test an activation and initialize its captures when it activates.
    Activation,
    /// Read the atom cells of an existing lane with its original captures.
    Progress {
        /// Previously fixed capture values in checked declaration order.
        captures: &'a [Value],
    },
    /// Read the guard and applicable capture initializers while the
    /// infinite-trace product continues on each defined letter.
    Liveness {
        /// Read the guarded activation's condition at this position.
        guard: bool,
        /// Read capture initializers for an eligible activation here.
        initialize_captures: bool,
        /// Captures already fixed for the active lane.
        captures: Option<&'a [Value]>,
    },
}

/// Owned C4 readings for one visit of the prepared TL property.
#[derive(Default)]
pub struct TemporalPositionReading {
    /// The requested activation reading, if this visit tested an activation.
    pub activation: Option<AtomReading>,
    /// The capture reading and declaration-order values produced by a true activation.
    pub captures: Option<(CaptureReading, Vec<Value>)>,
    /// Prepared TL cells for a progressing lane or a true activation with fixed captures.
    pub atoms: Vec<AtomCell>,
}

/// One scoped visit's checked activation and captures with owned TL branches.
pub struct TemporalPositionProgress<T = TemporalTransition> {
    /// Guard result when the visit starts an activation.
    pub activation: Option<AtomReading>,
    /// Capture result and declaration-order values for a true activation.
    pub captures: Option<(CaptureReading, Vec<Value>)>,
    /// Ordered branches, settled before the position loan is released.
    pub transitions: Vec<T>,
}

/// Exact position-owned C4 atom source for one TL progression call.
pub struct TemporalPositionAtoms<'read, 'owner, 'authority> {
    position: u64,
    atoms: &'read [(FormulaNodeId, usize)],
    reader: Option<&'read mut BoundAtomReader<'owner>>,
    authorize_loop: Option<&'read mut TemporalLoopAuthority<'authority>>,
    diagnostics: Vec<(FormulaNodeId, TemporalRowError)>,
    eligible: Option<bool>,
}

impl TemporalPositionAtoms<'_, '_, '_> {
    pub(super) fn activation_eligible(&self) -> Option<bool> {
        self.eligible
    }
}

/// Authorization supplied by the product owner for its precise closing target.
pub type TemporalLoopAuthority<'a> = dyn FnMut(&TemporalPullLoopScope<'_>) -> bool + 'a;

impl TemporalAtoms for TemporalPositionAtoms<'_, '_, '_> {
    type Error = TemporalRowError;

    fn read(&mut self, key: AtomCellKey) -> Result<AtomAnswer, Self::Error> {
        if key.position != self.position {
            return Err(TemporalRowError::Demand(key));
        }
        let atom = usize::try_from(key.slot.value())
            .map(FormulaNodeId::from_arena_index)
            .map_err(|_| TemporalRowError::Demand(key))?;
        if self
            .atoms
            .binary_search_by_key(&atom, |(atom, _)| *atom)
            .is_err()
        {
            return Err(TemporalRowError::Demand(key));
        }
        let reader = self.reader.as_mut().ok_or(TemporalRowError::Demand(key))?;
        match atom_cell(atom, reader(atom)) {
            Ok(cell) => Ok(AtomAnswer::Cell(cell)),
            Err(error) if deferred_atom_diagnostic(&error) => {
                self.diagnostics.try_reserve(1)?;
                self.diagnostics.push((atom, error));
                Ok(AtomAnswer::Blocked)
            }
            Err(error) => Err(error),
        }
    }
}

impl TemporalPullLoopAdmission for TemporalPositionAtoms<'_, '_, '_> {
    fn admits(&mut self, scope: &TemporalPullLoopScope<'_>) -> bool {
        scope.closing_position() == self.position
            && self
                .authorize_loop
                .as_mut()
                .is_some_and(|authorize| authorize(scope))
    }
}

impl TemporalPositionAtoms<'_, '_, '_> {
    fn settle<T>(
        self,
        result: Result<T, TemporalReadError<TemporalRowError>>,
    ) -> Result<T, TemporalRowError> {
        match result {
            Ok(value) => Ok(value),
            Err(TemporalReadError::Atom { source, .. }) => Err(source),
            Err(TemporalReadError::Temporal(error)) => Err(TemporalRowError::Progress(error)),
            Err(TemporalReadError::Blocked { key }) => {
                let mut diagnostics = self.diagnostics;
                diagnostics.sort_unstable_by_key(|(atom, _)| *atom);
                let mut first_undefined = None;
                for (_, error) in diagnostics {
                    fold_atom_diagnostic(&mut first_undefined, error)?;
                }
                Err(first_undefined.unwrap_or(TemporalRowError::UnmatchedBlock(key)))
            }
        }
    }
}

/// One compiled TL property and its C4 atom mapping for a checked occurrence.
#[derive(Clone)]
pub struct TemporalRowAdapter<'a, 's, 'm> {
    prepared: &'a PreparedClauseLetters<'s, 'm>,
    plan: std::sync::Arc<TemporalRowPlan>,
}

/// The checked occurrence's TL program and slot map, independent of how C4
/// lends a particular row.
pub(super) struct TemporalRowPlan {
    program: TemporalProgram,
    activation: Activation,
    /// Checked-source order with the corresponding TL cell offset.
    atoms: Vec<(FormulaNodeId, usize)>,
}

impl TemporalRowPlan {
    pub(super) fn prepare(
        clause: &CheckedTemporalClause,
        extent: DiscreteExtent,
        registry: ExecutionRegistryIdentity,
        identity: PreparedFormulaIdentity,
        limits: PreparationLimits,
        eval: &mut EvalContext<'_>,
    ) -> Result<Self, TemporalRowError> {
        eval.bounds().poll().map_err(TemporalRowError::Stopped)?;
        let profile = match clause.profile() {
            TemporalProfile::EventPositionFalseExtension
            | TemporalProfile::FixedSampleFalseExtension => DiscreteProfile::MixedFiniteV1,
            TemporalProfile::InfiniteTrace => DiscreteProfile::InfiniteTraceV1,
            profile @ (TemporalProfile::TimestampedEventFiniteWindow | TemporalProfile::Timed) => {
                return Err(TemporalRowError::Profile(profile));
            }
        };
        let graph = RowFormula::project(clause.formula(), limits)?;
        let mut host = PreparationHost { eval, stop: None };
        let plan = PreparedPlan::prepare(
            DiscreteGraphInput {
                edition: DISCRETE_GRAPH_V1,
                profile: profile.as_str(),
                extent,
                root: graph.root,
                prepared_formula: identity,
                nodes: &graph.nodes,
                atom_slots: &graph.slots,
            },
            registry,
            limits,
            &mut host,
        )
        .map_err(|error| match host.stop.take() {
            Some(stop) => TemporalRowError::Stopped(stop),
            None => TemporalRowError::Prepare(error),
        })?;
        let mut atoms = Vec::new();
        atoms.try_reserve_exact(plan.atom_read_order().len())?;
        for (cell, &slot) in plan.atom_read_order().iter().enumerate() {
            let index = usize::try_from(slot)
                .ok()
                .and_then(|index| graph.slots.get(index))
                .and_then(|entry| usize::try_from(entry.identity().value()).ok())
                .ok_or(TemporalRowError::Index)?;
            atoms.push((FormulaNodeId::from_arena_index(index), cell));
        }
        atoms.sort_unstable();
        let program =
            TemporalProgram::compile(plan.property()).map_err(TemporalRowError::Compile)?;
        host.eval
            .bounds()
            .poll()
            .map_err(TemporalRowError::Stopped)?;
        Ok(Self {
            program,
            activation: clause.activation(),
            atoms,
        })
    }
}

impl<'a, 's, 'm> TemporalRowAdapter<'a, 's, 'm> {
    /// Compile the checked occurrence into one TL property and bind its atom
    /// slots. The product supplies the extent, registry and formula identity
    /// for this occurrence and uses its existing preparation limits.
    pub fn prepare(
        prepared: &'a PreparedClauseLetters<'s, 'm>,
        extent: DiscreteExtent,
        registry: ExecutionRegistryIdentity,
        identity: PreparedFormulaIdentity,
        limits: PreparationLimits,
        eval: &mut EvalContext<'_>,
    ) -> Result<Self, TemporalRowError> {
        let plan =
            TemporalRowPlan::prepare(prepared.clause(), extent, registry, identity, limits, eval)?;
        Ok(Self {
            prepared,
            plan: std::sync::Arc::new(plan),
        })
    }

    /// The compiled property for ordered TL initial and successor transitions.
    pub fn program(&self) -> &TemporalProgram {
        &self.plan.program
    }

    /// Read one authenticated visit under a single C4 position binding.
    ///
    /// A true activation reads captures in declaration order. A false or
    /// undefined activation stops at the activation reading. An undefined
    /// capture returns the initialized prefix and its typed cause. Cells
    /// are laid out in prepared TL order after C4 reads in checked order.
    /// The returned values can outlive this observation loan.
    ///
    /// # Errors
    /// Preserves the original typed authentication, guard, capture, or atom failure.
    #[implements("FR-1097-AC-10")]
    pub fn read_position(
        &self,
        reader: &mut BorrowedPredicateReader<'_, '_, '_, '_>,
        instance: &ModelInstance,
        context: &ObservationContext<'_>,
        read: TemporalPositionRead<'_>,
    ) -> Result<TemporalPositionReading, TemporalRowError> {
        let mut result = TemporalPositionReading::default();
        self.read_position_into(reader, instance, context, read, &mut result)?;
        Ok(result)
    }

    fn read_position_into(
        &self,
        reader: &mut BorrowedPredicateReader<'_, '_, '_, '_>,
        instance: &ModelInstance,
        context: &ObservationContext<'_>,
        read: TemporalPositionRead<'_>,
        result: &mut TemporalPositionReading,
    ) -> Result<(), TemporalRowError> {
        result.atoms.clear();
        self.with_position_atoms(
            reader,
            instance,
            context,
            read,
            &mut result.activation,
            &mut result.captures,
            |read, _| {
                read.map_or(Ok(()), |read| {
                    read_ordered_cells(&self.plan.atoms, &mut result.atoms, read)
                })
            },
        )?;
        Ok(())
    }

    /// Progress TL within one authenticated C4 visit and return owned branches.
    ///
    /// `position` is the product's semantic stream position. The optional
    /// closing authority validates the exact loop scope before any atom read.
    #[implements("FR-1097-AC-10")]
    pub fn progress_position<T>(
        &self,
        reader: &mut BorrowedPredicateReader<'_, '_, '_, '_>,
        instance: &ModelInstance,
        context: &ObservationContext<'_>,
        read: TemporalPositionRead<'_>,
        position: u64,
        authorize_loop: Option<&mut TemporalLoopAuthority<'_>>,
        progress: impl FnOnce(
            &TemporalProgram,
            &mut TemporalPositionAtoms<'_, '_, '_>,
        ) -> Result<Vec<T>, TemporalReadError<TemporalRowError>>,
    ) -> Result<TemporalPositionProgress<T>, TemporalRowError> {
        let mut result = TemporalPositionProgress {
            activation: None,
            captures: None,
            transitions: Vec::new(),
        };
        result.transitions = self
            .with_position_atoms(
                reader,
                instance,
                context,
                read,
                &mut result.activation,
                &mut result.captures,
                |reader, eligible| {
                    self.plan
                        .progress(reader, eligible, position, authorize_loop, progress)
                },
            )?
            .unwrap_or_default();
        Ok(result)
    }

    /// Progress using the same prepared atom map on a materialized C4 loan.
    #[implements("FR-1097-AC-10")]
    pub(super) fn progress_materialized<T>(
        &self,
        letters: &dyn ModelLetters,
        authority: &C4MaterializedRead<'_>,
        instance: &ModelInstance,
        observation: C4MaterializedPosition<'_>,
        read: TemporalPositionRead<'_>,
        position: u64,
        eval: &mut EvalContext<'_>,
        progress: impl FnOnce(
            &TemporalProgram,
            &mut TemporalPositionAtoms<'_, '_, '_>,
        ) -> Result<Vec<T>, TemporalReadError<TemporalRowError>>,
    ) -> Result<TemporalPositionProgress<T>, TemporalRowError> {
        let original = letters
            .prepared_clause()
            .is_some_and(|prepared| std::ptr::addr_eq(prepared, self.prepared));
        if !original {
            return Err(materialized_fault("foreign-temporal-preparation"));
        }
        let mut result = TemporalPositionProgress {
            activation: None,
            captures: None,
            transitions: Vec::new(),
        };
        let mut progress = Some(progress);
        let mut outcome = None;
        letters
            .with_c4_position(authority, instance, observation, eval, &mut |bound| {
                let Some(progress) = progress.take() else {
                    outcome = Some(Err(materialized_fault("reused-temporal-position-loan")));
                    return;
                };
                outcome = Some(self.plan.with_bound_position_atoms(
                    bound,
                    read,
                    &mut result.activation,
                    &mut result.captures,
                    |reader, eligible| {
                        self.plan
                            .progress(reader, eligible, position, None, progress)
                    },
                ));
            })
            .map_err(TemporalRowError::Observation)?;
        result.transitions = outcome
            .ok_or_else(|| materialized_fault("missing-temporal-position-loan"))??
            .unwrap_or_default();
        Ok(result)
    }

    fn with_position_atoms<T>(
        &self,
        reader: &mut BorrowedPredicateReader<'_, '_, '_, '_>,
        instance: &ModelInstance,
        context: &ObservationContext<'_>,
        read: TemporalPositionRead<'_>,
        activation_reading: &mut Option<AtomReading>,
        capture_reading: &mut Option<(CaptureReading, Vec<Value>)>,
        use_atoms: impl FnOnce(
            Option<&mut BoundAtomReader<'_>>,
            Option<bool>,
        ) -> Result<T, TemporalRowError>,
    ) -> Result<Option<T>, TemporalRowError> {
        if self.plan.atoms.is_empty() && matches!(read, TemporalPositionRead::Progress { .. }) {
            reader
                .validate_observation(self.prepared, context)
                .map_err(TemporalRowError::Observation)?;
            return use_atoms(None, None).map(Some);
        }
        reader
            .with_position(self.prepared, instance, context, |bound| {
                self.plan.with_bound_position_atoms(
                    bound,
                    read,
                    activation_reading,
                    capture_reading,
                    use_atoms,
                )
            })
            .map_err(TemporalRowError::Observation)?
    }

    /// Read one position through the relation that owns the loan. The
    /// reusable output contains one cell per TL read slot on success and is
    /// empty on failure. Reads follow checked order to preserve the first
    /// witness when multiple atoms have no Boolean value.
    /// This uses the same position read as [Self::read_position] in progress mode.
    #[implements("FR-1097-AC-10")]
    pub fn read_cells(
        &self,
        reader: &mut BorrowedPredicateReader<'_, '_, '_, '_>,
        instance: &ModelInstance,
        captures: &[Value],
        context: &ObservationContext<'_>,
        cells: &mut Vec<AtomCell>,
    ) -> Result<(), TemporalRowError> {
        let mut result = TemporalPositionReading {
            atoms: std::mem::take(cells),
            ..TemporalPositionReading::default()
        };
        let outcome = self.read_position_into(
            reader,
            instance,
            context,
            TemporalPositionRead::Progress { captures },
            &mut result,
        );
        *cells = result.atoms;
        outcome.map_err(|error| match (error, self.plan.atoms.first()) {
            (TemporalRowError::Observation(source), Some(&(atom, _))) => {
                TemporalRowError::Read { atom, source }
            }
            (error, _) => error,
        })
    }
}

fn materialized_fault(invariant: &'static str) -> TemporalRowError {
    TemporalRowError::Observation(
        AtomStop::Fault(filament_semantic_value::catalog::InternalFault::new(
            "temporal-product",
            invariant,
        ))
        .into(),
    )
}

impl TemporalRowPlan {
    fn progress<T>(
        &self,
        reader: Option<&mut BoundAtomReader<'_>>,
        eligible: Option<bool>,
        position: u64,
        authorize_loop: Option<&mut TemporalLoopAuthority<'_>>,
        progress: impl FnOnce(
            &TemporalProgram,
            &mut TemporalPositionAtoms<'_, '_, '_>,
        ) -> Result<Vec<T>, TemporalReadError<TemporalRowError>>,
    ) -> Result<Vec<T>, TemporalRowError> {
        let mut source = TemporalPositionAtoms {
            position,
            atoms: &self.atoms,
            reader,
            authorize_loop,
            diagnostics: Vec::new(),
            eligible,
        };
        let progressed = progress(&self.program, &mut source);
        source.settle(progressed)
    }

    fn with_bound_position_atoms<T>(
        &self,
        bound: &mut BoundPredicateReader<'_, '_, '_, '_>,
        read: TemporalPositionRead<'_>,
        activation_reading: &mut Option<AtomReading>,
        capture_reading: &mut Option<(CaptureReading, Vec<Value>)>,
        use_atoms: impl FnOnce(
            Option<&mut BoundAtomReader<'_>>,
            Option<bool>,
        ) -> Result<T, TemporalRowError>,
    ) -> Result<Option<T>, TemporalRowError> {
        let (captures, eligible) = match read {
            TemporalPositionRead::Activation => {
                let activation = match self.activation {
                    Activation::Each { guarded: true } => bound
                        .read_activation()
                        .map_err(TemporalRowError::Activation)?,
                    Activation::Origin | Activation::Each { guarded: false } => AtomReading::True,
                };
                let active = activation == AtomReading::True;
                *activation_reading = Some(activation);
                if !active {
                    return Ok(None);
                }
                let captured = bound.read_captures().map_err(TemporalRowError::Captures)?;
                let (reading, values) = capture_reading.insert(captured);
                if *reading != CaptureReading::Fixed {
                    return Ok(None);
                }
                (Some(values.as_slice()), Some(true))
            }
            TemporalPositionRead::Progress { captures } => (Some(captures), None),
            TemporalPositionRead::Liveness {
                guard,
                initialize_captures,
                captures,
            } => {
                let eligible = if guard {
                    let activation = bound
                        .read_activation()
                        .map_err(TemporalRowError::Activation)?;
                    let eligible = activation == AtomReading::True;
                    let defined = !matches!(activation, AtomReading::Undefined(_));
                    *activation_reading = Some(activation);
                    if !defined {
                        return Ok(None);
                    }
                    Some(eligible)
                } else {
                    None
                };
                let captures = if initialize_captures && eligible.unwrap_or(true) {
                    let captured = bound.read_captures().map_err(TemporalRowError::Captures)?;
                    let (reading, values) = capture_reading.insert(captured);
                    if *reading != CaptureReading::Fixed {
                        return Ok(None);
                    }
                    captures.or(Some(values.as_slice()))
                } else {
                    captures
                };
                (captures, eligible)
            }
        };
        let use_atoms = |read: &mut BoundAtomReader<'_>| use_atoms(Some(read), eligible).map(Some);
        match captures {
            Some(captures) => bound.with_atoms(captures, use_atoms),
            None => bound.with_uncaptured_atoms(use_atoms),
        }
    }
}

struct PreparationHost<'eval, 'bounds> {
    eval: &'eval EvalContext<'bounds>,
    stop: Option<Stop>,
}

/// Reserve TL plan storage under the original FSL execution owner.
pub fn reserve_temporal_storage(
    eval: &EvalContext<'_>,
    bytes: u64,
) -> Result<StorageReservation, Stop> {
    let mut lease = eval.builder().reserve(bytes)?;
    let mut remaining = bytes;
    Ok(StorageReservation::new(bytes, move |released| {
        remaining = remaining.saturating_sub(released);
        let _ = lease.resize(remaining);
    }))
}

impl ExecutionHost for PreparationHost<'_, '_> {
    type Payload = ();

    fn poll_cancel(&mut self) -> Result<(), HostStop<()>> {
        self.eval.bounds().poll().map_err(|stop| {
            self.stop = Some(stop);
            HostStop::Cancelled(())
        })
    }

    fn charge_work(&mut self, _units: u64) -> Result<(), HostStop<()>> {
        Ok(())
    }

    fn reserve_storage(&mut self, bytes: u64) -> Result<StorageReservation, HostStop<()>> {
        reserve_temporal_storage(self.eval, bytes).map_err(|stop| {
            self.stop = Some(stop);
            HostStop::Storage(())
        })
    }

    fn position_available(&mut self, _position: u64) -> Result<bool, HostStop<()>> {
        Ok(false)
    }

    fn read_atom(
        &mut self,
        _position: u64,
        _slot: AtomSlotIdentity,
    ) -> Result<AtomCell, HostStop<()>> {
        Err(HostStop::ReadFailure(()))
    }
}

struct RowFormula {
    nodes: Vec<DiscreteNode>,
    slots: Vec<DiscreteAtomSlot>,
    root: u64,
}

impl RowFormula {
    fn project(
        formula: &CheckedFormula,
        limits: PreparationLimits,
    ) -> Result<Self, TemporalRowError> {
        let source = formula.nodes();
        let node_count = u64::try_from(source.len()).map_err(|_| TemporalRowError::Index)?;
        if node_count > limits.graph.max_nodes {
            return Err(TemporalRowError::GraphLimit {
                kind: "nodes",
                limit: limits.graph.max_nodes,
            });
        }
        let atom_count = source
            .iter()
            .filter(|node| matches!(node, FormulaNode::Holds))
            .count();
        if u64::try_from(atom_count).map_err(|_| TemporalRowError::Index)?
            > limits.graph.max_atom_slots
        {
            return Err(TemporalRowError::GraphLimit {
                kind: "atom slots",
                limit: limits.graph.max_atom_slots,
            });
        }
        // Checked arenas put operators before operands, while the TL graph
        // puts operands first. Slot identities retain the checked arena index.
        let last = node_count.checked_sub(1).ok_or(TemporalRowError::Index)?;
        let row = |atom: FormulaNodeId| {
            u64::try_from(atom.index())
                .ok()
                .and_then(|index| last.checked_sub(index))
                .ok_or(TemporalRowError::Index)
        };
        let mut nodes = Vec::new();
        let mut slots = Vec::new();
        nodes.try_reserve_exact(source.len())?;
        slots.try_reserve_exact(atom_count)?;
        for (index, node) in source.iter().enumerate().rev() {
            let atom = FormulaNodeId::from_arena_index(index);
            let occurrence_index = row(atom)?;
            let kind = project_node(node, atom, &row, &mut slots)?;
            nodes.push(DiscreteNode {
                occurrence_index,
                subformula: PreparedSubformulaIdentity::new(occurrence_index),
                kind,
            });
        }
        Ok(Self {
            nodes,
            slots,
            root: row(formula.root())?,
        })
    }
}

fn project_node(
    node: &FormulaNode,
    source: FormulaNodeId,
    row: &impl Fn(FormulaNodeId) -> Result<u64, TemporalRowError>,
    slots: &mut Vec<DiscreteAtomSlot>,
) -> Result<DiscreteNodeKind, TemporalRowError> {
    use DiscreteNodeKind as D;
    Ok(match node {
        FormulaNode::Constant(false) => D::False,
        FormulaNode::Constant(true) => D::True,
        FormulaNode::Holds => {
            let atom = u64::try_from(source.index()).map_err(|_| TemporalRowError::Index)?;
            let slot = u64::try_from(slots.len()).map_err(|_| TemporalRowError::Index)?;
            slots.push(DiscreteAtomSlot::new(AtomSlotIdentity::new(atom)));
            D::Atom { slot }
        }
        FormulaNode::Aggregate => return Err(TemporalRowError::Aggregate(source)),
        FormulaNode::Not(operand) => D::Not {
            operand: row(*operand)?,
        },
        FormulaNode::And(left, right) => D::And {
            left: row(*left)?,
            right: row(*right)?,
        },
        FormulaNode::Or(left, right) => D::Or {
            left: row(*left)?,
            right: row(*right)?,
        },
        FormulaNode::Implies(left, right) => D::Implies {
            left: row(*left)?,
            right: row(*right)?,
        },
        FormulaNode::Unary {
            operator,
            interval,
            operand,
        } => {
            let interval = project_interval(interval.as_ref())?;
            let operand = row(*operand)?;
            match operator {
                UnaryTemporal::Eventually => D::Future { interval, operand },
                UnaryTemporal::Always => D::Globally { interval, operand },
                UnaryTemporal::Once => D::Once { interval, operand },
                UnaryTemporal::Historically => D::Historically { interval, operand },
            }
        }
        FormulaNode::Binary {
            operator,
            interval,
            left,
            right,
        } => {
            let interval = project_interval(interval.as_ref())?;
            let left = row(*left)?;
            let right = row(*right)?;
            match operator {
                BinaryTemporal::Until => D::Until {
                    interval,
                    left,
                    right,
                },
                BinaryTemporal::Release => D::Release {
                    interval,
                    left,
                    right,
                },
                BinaryTemporal::Since => D::Since {
                    interval,
                    left,
                    right,
                },
                BinaryTemporal::Triggered => D::Triggered {
                    interval,
                    left,
                    right,
                },
            }
        }
    })
}

fn project_interval(
    interval: Option<&CheckedInterval>,
) -> Result<DiscreteInterval, TemporalRowError> {
    Ok(match interval {
        None => DiscreteInterval {
            start: 0,
            end: None,
        },
        Some(CheckedInterval::Steps(steps)) => DiscreteInterval {
            start: steps.lower(),
            end: match steps.upper() {
                TemporalUpper::Finite(end) => Some(end),
                TemporalUpper::Open => None,
            },
        },
        Some(CheckedInterval::Timed(_)) => return Err(TemporalRowError::TimedInterval),
    })
}

fn read_ordered_cells(
    atoms: &[(FormulaNodeId, usize)],
    cells: &mut Vec<AtomCell>,
    mut read: impl FnMut(FormulaNodeId) -> Result<PredicateReading, BorrowedPredicateError>,
) -> Result<(), TemporalRowError> {
    cells.clear();
    cells.try_reserve_exact(atoms.len())?;
    cells.resize(atoms.len(), AtomCell::Known(false));
    let result = (|| {
        let mut first_undefined = None;
        for &(atom, cell) in atoms {
            match atom_cell(atom, read(atom)) {
                Ok(value) => cells[cell] = value,
                Err(error) => fold_atom_diagnostic(&mut first_undefined, error)?,
            }
        }
        first_undefined.map_or(Ok(()), Err)
    })();
    if result.is_err() {
        cells.clear();
    }
    result
}

fn atom_cell(
    atom: FormulaNodeId,
    reading: Result<PredicateReading, BorrowedPredicateError>,
) -> Result<AtomCell, TemporalRowError> {
    match reading.map_err(|source| TemporalRowError::Read { atom, source })? {
        PredicateReading::True => Ok(AtomCell::Known(true)),
        PredicateReading::False => Ok(AtomCell::Known(false)),
        PredicateReading::Refused(outcome)
            if matches!(outcome.as_ref(), ClauseOutcome::FamilyIncomplete(_)) =>
        {
            Err(TemporalRowError::Incomplete { atom, outcome })
        }
        reading @ (PredicateReading::Undefined { .. } | PredicateReading::Refused(_)) => {
            Err(TemporalRowError::NonBoolean { atom, reading })
        }
    }
}

fn deferred_atom_diagnostic(error: &TemporalRowError) -> bool {
    match error {
        TemporalRowError::Read {
            source: BorrowedPredicateError::MissingClaim,
            ..
        }
        | TemporalRowError::Incomplete { .. }
        | TemporalRowError::NonBoolean {
            reading: PredicateReading::Undefined { .. },
            ..
        } => true,
        TemporalRowError::NonBoolean {
            reading: PredicateReading::Refused(outcome),
            ..
        } => !matches!(
            outcome.as_ref(),
            ClauseOutcome::Allocation { .. }
                | ClauseOutcome::KernelStopped(_)
                | ClauseOutcome::Stopped(_)
        ),
        _ => false,
    }
}

fn fold_atom_diagnostic(
    first_undefined: &mut Option<TemporalRowError>,
    error: TemporalRowError,
) -> Result<(), TemporalRowError> {
    match &error {
        TemporalRowError::NonBoolean {
            reading: PredicateReading::Undefined { .. },
            ..
        } => {
            first_undefined.get_or_insert(error);
            Ok(())
        }
        TemporalRowError::NonBoolean {
            reading: PredicateReading::Refused(_),
            ..
        } => Err(first_undefined.take().unwrap_or(error)),
        _ => Err(error),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::Undefined;
    use fsl_eval::simulation::model::ClauseOutcome;
    use fsl_eval::temporal::UndefinedCause;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1097-AC-10")]
    fn temporal_demand_folds_only_visited_diagnostics_in_checked_order() {
        let first = FormulaNodeId::from_arena_index(2);
        let second = FormulaNodeId::from_arena_index(4);
        let key = |slot| AtomCellKey {
            position: 9,
            slot: AtomSlotIdentity::new(slot),
        };
        let atoms = [(first, 1), (second, 0)];
        let mut visited = Vec::new();
        for missing_claim in [false, true] {
            let mut read = |atom| {
                visited.push(atom);
                if atom == first {
                    Ok(PredicateReading::Undefined {
                        cause: UndefinedCause::Kernel(Undefined::DivisionByZero),
                        location: None,
                    })
                } else if missing_claim {
                    Err(BorrowedPredicateError::MissingClaim)
                } else {
                    Ok(PredicateReading::Refused(std::sync::Arc::new(
                        ClauseOutcome::NotBoolean,
                    )))
                }
            };
            let mut source = TemporalPositionAtoms {
                position: 9,
                atoms: &atoms,
                reader: Some(&mut read),
                authorize_loop: None,
                diagnostics: Vec::new(),
                eligible: None,
            };
            assert!(matches!(
                source.read(key(3)),
                Err(TemporalRowError::Demand(_))
            ));
            assert!(matches!(source.read(key(4)), Ok(AtomAnswer::Blocked)));
            assert!(matches!(source.read(key(2)), Ok(AtomAnswer::Blocked)));
            let settled = source.settle::<()>(Err(TemporalReadError::Blocked { key: key(4) }));
            if missing_claim {
                assert!(matches!(
                    settled,
                    Err(TemporalRowError::Read {
                        atom,
                        source: BorrowedPredicateError::MissingClaim,
                    }) if atom == second
                ));
            } else {
                assert!(matches!(
                    settled,
                    Err(TemporalRowError::NonBoolean {
                        atom,
                        reading: PredicateReading::Undefined { .. },
                    }) if atom == first
                ));
            }
            assert_eq!(visited.as_slice(), &[second, first]);
            visited.clear();
        }
    }

    #[test]
    #[trace("FR-1097-AC-10")]
    fn temporal_cells_keep_the_first_checked_witness() {
        let first = FormulaNodeId::from_arena_index(2);
        let second = FormulaNodeId::from_arena_index(4);
        let atoms = [(first, 1), (second, 0)];
        let mut cells = vec![AtomCell::Known(true)];
        let undefined = || PredicateReading::Undefined {
            cause: UndefinedCause::Kernel(Undefined::DivisionByZero),
            location: None,
        };
        let outcome = read_ordered_cells(&atoms, &mut cells, |atom| {
            Ok(if atom == first {
                undefined()
            } else {
                PredicateReading::Refused(std::sync::Arc::new(ClauseOutcome::NotBoolean))
            })
        });
        assert!(matches!(outcome, Err(TemporalRowError::NonBoolean {
            atom,
            reading: PredicateReading::Undefined {
                cause: UndefinedCause::Kernel(Undefined::DivisionByZero), ..
            }
        }) if atom == first));
        assert!(cells.is_empty());

        let outcome = read_ordered_cells(&atoms, &mut cells, |atom| {
            if atom == first {
                Ok(undefined())
            } else {
                Err(BorrowedPredicateError::MissingClaim)
            }
        });
        assert!(matches!(outcome, Err(TemporalRowError::Read {
            atom, source: BorrowedPredicateError::MissingClaim
        }) if atom == second));
        assert!(cells.is_empty());

        let incomplete = std::sync::Arc::new(ClauseOutcome::FamilyIncomplete(Box::new(
            fsl_eval::semantic_incomplete::snapshot(Box::new(
                filament_semantic_value::incomplete::UnavailableObservation::new(7),
            )),
        )));
        let outcome = read_ordered_cells(&atoms, &mut cells, |atom| {
            Ok(if atom == first {
                undefined()
            } else {
                PredicateReading::Refused(incomplete.clone())
            })
        });
        assert!(
            matches!(outcome, Err(TemporalRowError::Incomplete { atom, outcome })
            if atom == second && std::sync::Arc::ptr_eq(&outcome, &incomplete))
        );
        assert!(cells.is_empty());
    }
}
