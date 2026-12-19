// SPDX-License-Identifier: AGPL-3.0-or-later
//! One native producer arena and original retention ledger for the whole request.

use ix_trace_rs::implements;

use std::cell::RefCell;

use fsl_foundation::budget::{DiagnosticBudget, DiagnosticGrant};

use super::producer::Producers;

mod family_projection;
mod owned_stream;

pub use owned_stream::OwnedDiagnosticStream;
mod package_factory;
mod package_preparation;
#[cfg(test)]
mod population_bound_tests;
mod reader_roots;
mod recovery;
#[cfg(test)]
mod slot_reservation_tests;
mod source_factory;

/// The operational state shared by every applicable item of one request.
///
/// This borrows the original diagnostic owner and grant. It owns no replacement
/// allowance or counter: native productions, input backing and reference origins
/// use the same arena throughout dispatch. Native systems enter by move only
/// after their semantic settlement has captured its cancellation authority.
pub struct LoadBufferingDiagnostics<'owner> {
    owner: &'owner DiagnosticBudget,
    grant: &'owner DiagnosticGrant,
    producers: RefCell<Producers<'owner>>,
    // Actual original native keys kept by surviving emitted report points.
    // None is a real initialized pending output slot, never a byte receipt.
    published_point_nodes: RefCell<Vec<Option<filament_exact::NodeKey>>>,
}

impl<'owner> LoadBufferingDiagnostics<'owner> {
    /// Create the one request arena after actual grant admission, before items
    /// dispatch. Its empty ledgers allocate nothing and charge no verdict.
    #[implements("FR-226-AC-13")]
    pub fn new(owner: &'owner DiagnosticBudget, grant: &'owner DiagnosticGrant) -> Self {
        Self {
            owner,
            grant,
            producers: RefCell::new(Producers::new(owner)),
            published_point_nodes: RefCell::new(Vec::new()),
        }
    }

    /// Borrow the actual request-wide diagnostic owner for a typed output
    /// reservation prepared before this producer starts its frontier.
    #[implements("FR-226-AC-13")]
    pub fn diagnostic_budget(&self) -> &'owner DiagnosticBudget {
        self.owner
    }
    /// Use this request's SAME arena to project the original native family.
    /// A projection failure returns both original owners, never a replacement
    /// semantic cause or a fresh allowance.
    #[allow(
        clippy::result_large_err,
        reason = "Return the original semantic stop and native projection owner by move after denial"
    )]
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn project_native_evaluation(
        &self,
        original: fsl_foundation::diagnostic::DiagnosticEvaluation<
            fsl_semantics::model::object_environment::ReferenceOrigins,
        >,
    ) -> Result<
        fsl_foundation::diagnostic::DiagnosticEvaluation<
            fsl_semantics::model::object_environment::ReferenceOrigins,
        >,
        (
            fsl_foundation::diagnostic::DiagnosticEvaluation<
                fsl_semantics::model::object_environment::ReferenceOrigins,
            >,
            family_projection::FamilyProjectionError,
        ),
    > {
        family_projection::project(original, &mut self.producers.borrow_mut())
    }

    /// Reserve/initialize the real request-root slot before frontier work.
    /// A final cause can then MOVE its pre-admitted key into this slot even
    /// after denial; it never clones/grows/polls another allowance at stop.
    #[implements("FR-226-AC-13")]
    fn prepare_report_point_slot(&self) -> Result<usize, super::native::Stop> {
        let mut nodes = self.published_point_nodes.borrow_mut();
        field_setup_slot(self.owner, &mut nodes)?;
        let index = nodes.len();
        nodes.push(None);
        Ok(index)
    }

    #[implements("FR-226-AC-13")]
    fn finish_report_point_slot(
        &self,
        index: usize,
        node: Option<filament_exact::NodeKey>,
    ) -> Result<(), fsl_foundation::diagnostic::DiagnosticFrameError> {
        let mut nodes = self.published_point_nodes.borrow_mut();
        let Some(slot) = nodes.get_mut(index) else {
            return Err(fsl_foundation::diagnostic::DiagnosticFrameError::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "diagnostic-report-roots",
                    "the-original-pending-report-root-slot-exists",
                ),
            ));
        };
        *slot = node;
        Ok(())
    }
}

// The checkpoint's genuine original-owner preparer is shared immediately.
// Tests retain their existing diagnostics::prepare_source_points spelling.
pub(super) use super::point_preparation::prepare_source_points;
pub(super) use super::point_preparation::{
    add_source_body_points, finish_point_construction, point_fault, point_overflow,
};

/// Own the actual field roots after the guarded native owner visitor returns.
/// The same request ledger pins their payload; these are the separately funded
/// setup holders used to lend explicit baseline roots to the real H invocation.
/// No native guard-scoped borrow escapes, and no metadata table is reconstructed.
pub(super) struct PreparedFieldProducts<'owner> {
    owner: &'owner DiagnosticBudget,
    kept: Vec<std::sync::Arc<Vec<fsl_semantics::model::state::StateField>>>,
}

impl PreparedFieldProducts<'_> {
    /// Each borrowed baseline reference slot is admitted before initialization.
    /// Its lifetime borrows the original strong keeper; it is not a fresh Arc
    /// clone, a payload receipt, or a second backing registration.
    #[implements("FR-226-AC-13")]
    pub(super) fn references(
        &self,
    ) -> Result<
        Vec<&std::sync::Arc<Vec<fsl_semantics::model::state::StateField>>>,
        super::admission::ProjectionStop,
    > {
        let mut references = Vec::new();
        super::driver::work(self.owner, 1)?;
        let mut kept = self.kept.iter();
        loop {
            super::driver::work(self.owner, 1)?;
            let Some(fields) = kept.next() else {
                return Ok(references);
            };
            field_setup_slot(self.owner, &mut references)?;
            references.push(fields);
        }
    }
}

/// Actual source/package setup and native component controls use this SAME
/// original owner path. Both declared-only cache Arcs and upper Clock-derived
/// COW products come from the original ModelSystem visitor, never an injected
/// map or metadata selected by equal contents.
#[implements("FR-226-AC-13")]
pub(super) fn prepare_field_products<'owner>(
    model: &crate::simulation::model::ModelSystem<'_>,
    owner: &'owner DiagnosticBudget,
    producers: &mut Producers<'_>,
) -> Result<PreparedFieldProducts<'owner>, super::native::Stop> {
    use super::admission::ProjectionStop;
    use std::sync::Arc;

    if !producers.shares_owner_with(owner) {
        return Err(
            ProjectionStop::Fault(filament_semantic_value::catalog::InternalFault::new(
                "diagnostic-field-preparation",
                "field-products-share-the-request-producer-owner",
            ))
            .into(),
        );
    }
    let mut prepared = PreparedFieldProducts {
        owner,
        kept: Vec::new(),
    };
    model.try_for_each_prepared_field_product(
        &mut |units| {
            owner
                .bounds()
                .poll()
                .map_err(fsl_foundation::budget::BudgetStop::from)
                .map_err(|original| {
                    super::native::Stop::Projection(ProjectionStop::Owned(original))
                })
        },
        &mut |fields| {
            // Dedup ONLY actual shared storage under already held strong Arcs.
            // This is a retention-root list, never H compatibility, identity,
            // semantic equality, or a value/occurrence membership inference.
            super::driver::work(owner, 1)?;
            let mut held = prepared.kept.iter();
            loop {
                super::driver::work(owner, 1)?;
                let Some(existing) = held.next() else { break };
                if Arc::ptr_eq(existing, fields) {
                    return Ok(());
                }
            }
            producers.retain_state_fields(fields)?;
            owner.retain(8).map_err(ProjectionStop::Owned)?;
            super::driver::work(owner, 1)?;
            let fields = Arc::clone(fields);
            field_setup_slot(owner, &mut prepared.kept)?;
            prepared.kept.push(fields);
            Ok(())
        },
        &mut |original| {
            super::native::Stop::Observation(
                fsl_semantics::model::observation::ObservationPreparationError::Native(original),
            )
        },
    )?;
    Ok(prepared)
}

/// Complete the SAME original retained O after actual native field products
/// enter this request's ledger. Its native helper registers the actual returned
/// first state's original custody before O. No lazy ordinary getter, state/O copy,
/// population search or synthesized observation is used by this continuation.
#[implements("FR-226-AC-13")]
fn prepare_first_native_context<'owner>(
    model: &mut crate::simulation::model::ModelSystem<'_>,
    owner: &'owner DiagnosticBudget,
    producers: &mut Producers<'_>,
    session: filament_eval::SessionLimits,
) -> Result<PreparedFieldProducts<'owner>, super::native::Stop> {
    if matches!(model.prepared_precheck_context(), Some(Err(_))) {
        return match super::native::prepare_precheck_observation(model, producers, session) {
            Err(original) => Err(original),
            Ok(()) => Err(super::native::Stop::Invariant(
                crate::simulation::protocol::ProtocolRefusal::fault(
                    "the-native-observation-owner-moves-its-original-cached-error",
                ),
            )),
        };
    }
    let fields = prepare_field_products(model, owner, producers)?;
    // The stable native helper owns FIRST -> actual custody registration -> O,
    // for both cold and already cached FIRST. A baseline never registers it.
    // The actual owner distinguishes an existing O, original native failure,
    // missing O, true exhausted state cache, and unprepared state. We preserve
    // its original result and first ConstructionAdmission stop unchanged.
    super::native::prepare_precheck_observation(model, producers, session)?;
    Ok(fields)
}

#[implements("FR-226-AC-13")]
#[implements("FR-226-AC-16")]
fn field_setup_slot<T>(
    owner: &DiagnosticBudget,
    values: &mut Vec<T>,
) -> Result<(), super::admission::ProjectionStop> {
    use super::admission::ProjectionStop;
    super::driver::work(owner, 1)?;
    let slot = u64::try_from(std::mem::size_of::<T>()).map_err(|_| super::driver::overflow())?;
    // Initialized length is charged even when allocator capacity is spare.
    owner.retain(slot).map_err(ProjectionStop::Owned)?;
    if values.len() == values.capacity() {
        values
            .len()
            .checked_add(1)
            .ok_or_else(super::driver::overflow)?;
        // This zero-work check is the SAME original owner's cancellation /
        // first-stop boundary. Physical capacity is not another retained fee.
        super::driver::work(owner, 0)?;
        values
            .try_reserve_exact(1)
            .map_err(|original| ProjectionStop::VecReservation {
                additional: 1,
                original,
            })?;
    }
    Ok(())
}

/// Setup retains the actual native stop or the original higher-owned point
/// projection refusal. These are separate owners, not a replacement wire cause.
///
pub(super) enum SetupStop {
    Driver(Box<super::driver::Stop>),
    Native(Box<super::native::Stop>),
    Point(fsl_foundation::budget::DiagnosticProjectionError),

    Preparation(fsl_package_read::BareProtocolPreparationError),

    Universe(crate::simulation::model::UniverseError),
}
impl core::fmt::Debug for SetupStop {
    fn fmt(&self, formatter: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Driver(original) => formatter.debug_tuple("Driver").field(original).finish(),
            Self::Native(original) => formatter.debug_tuple("Native").field(original).finish(),
            Self::Point(original) => formatter.debug_tuple("Point").field(original).finish(),
            Self::Preparation(original) => formatter
                .debug_tuple("Preparation")
                .field(original)
                .finish(),
            Self::Universe(original) => formatter.debug_tuple("Universe").field(original).finish(),
        }
    }
}
impl SetupStop {
    pub(super) fn driver(stop: super::driver::Stop) -> Self {
        Self::Driver(Box::new(stop))
    }

    pub(super) fn native(stop: super::native::Stop) -> Self {
        Self::Native(Box::new(stop))
    }
}
impl From<super::admission::ProjectionStop> for SetupStop {
    #[implements("FR-226-AC-13")]
    fn from(original: super::admission::ProjectionStop) -> Self {
        Self::native(super::native::Stop::Projection(original))
    }
}

/// A wire point column aligned to ONE original prepared native table. The
/// callback is the owning result format's original point codec; it runs only
/// during setup, with the actual request owner. Neither H nor the VM executes
/// through that callback. No raw row index can construct this alignment.
pub(super) struct PreparedWirePoints<'table, 'authority, Where> {
    native: &'table crate::value::PreparedDiagnosticPoints<'authority>,
    ready: Vec<Option<Where>>,
    // Exact same-row native keys for current baseline and final report custody.
    // These are operational strong owners, not reconstructed point identities.
    nodes: Vec<Option<filament_exact::NodeKey>>,
}

impl<Where> PreparedWirePoints<'_, '_, Where> {
    /// Move the already projected point of the final restored native stop.
    /// This performs no allocation, clone, projection, charge or token poll.
    /// Unlocated stops and genuine absent occurrences remain absent.
    #[implements("FR-226-AC-13")]
    pub(super) fn take_selected(
        &mut self,
    ) -> Result<Option<Where>, fsl_foundation::diagnostic::DiagnosticFrameError> {
        let Some(index) = self.native.selected_index() else {
            return Ok(None);
        };
        let Some(ready) = self.ready.get_mut(index) else {
            return Err(fsl_foundation::diagnostic::DiagnosticFrameError::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "diagnostic-point-projection",
                    "the-original-selected-row-has-its-prepared-wire-column",
                ),
            ));
        };
        Ok(ready.take())
    }
    /// Move the SAME final selected row's actual key to the already initialized
    /// request output slot. No native point lookup/projection/clone is repeated.
    #[implements("FR-226-AC-13")]
    fn take_selected_node(
        &mut self,
    ) -> Result<Option<filament_exact::NodeKey>, fsl_foundation::diagnostic::DiagnosticFrameError>
    {
        let Some(index) = self.native.selected_index() else {
            return Ok(None);
        };
        let Some(node) = self.nodes.get_mut(index) else {
            return Err(fsl_foundation::diagnostic::DiagnosticFrameError::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "diagnostic-point-projection",
                    "the-original-selected-row-has-its-native-key-keeper",
                ),
            ));
        };
        Ok(node.take())
    }
}

/// Build the real prefrontier wire column from native borrowed occurrence
/// products. Its vector pays actual initialized slots, including absent rows;
/// each original codec owns its actual point payload/copy admission. The native
/// point preparer has already registered source node payloads in SAME Producers.
#[implements("FR-226-AC-13")]
pub(super) fn prepare_wire_points<'table, 'authority, Where>(
    points: &'table crate::value::PreparedDiagnosticPoints<'authority>,
    owner: &DiagnosticBudget,
    project: &mut impl FnMut(
        &filament_exact::NodeKey,
        &filament_exact::Origin,
        &DiagnosticBudget,
    ) -> Result<Where, fsl_foundation::budget::DiagnosticProjectionError>,
) -> Result<PreparedWirePoints<'table, 'authority, Where>, SetupStop> {
    let mut prepared = PreparedWirePoints {
        native: points,
        ready: Vec::new(),
        nodes: Vec::new(),
    };
    // Fixed final indexed moves are admitted before native work can stop.
    // Their actual keys/Where products remain in the aligned ready columns.
    super::driver::work(owner, 4).map_err(|original| SetupStop::native(original.into()))?;
    let result = points
        .try_for_each_occurrence(owner, &mut |index, occurrence| {
            if index != prepared.ready.len() {
                return Err(SetupStop::native(point_fault(
                    "wire-projection-preserves-every-original-row-index",
                )));
            }
            let point = match occurrence {
                Some((node, origin)) => {
                    Some(project(node, origin, owner).map_err(SetupStop::Point)?)
                }
                None => None,
            };
            field_setup_slot(owner, &mut prepared.ready)
                .map_err(|original| SetupStop::native(original.into()))?;
            prepared.ready.push(point);
            let node = match occurrence {
                Some((node, _)) => {
                    super::driver::work(owner, 1)
                        .map_err(|original| SetupStop::native(original.into()))?;
                    owner.retain(8).map_err(|original| {
                        SetupStop::native(super::native::Stop::Projection(
                            super::admission::ProjectionStop::Owned(original),
                        ))
                    })?;
                    Some(node.clone())
                }
                None => None,
            };
            field_setup_slot(owner, &mut prepared.nodes)
                .map_err(|original| SetupStop::native(original.into()))?;
            prepared.nodes.push(node);
            Ok(())
        })
        .map_err(|original| SetupStop::native(super::native::Stop::Frame(original)))?;
    result?;
    Ok(prepared)
}

/// Prepare package points only from the real cached first state/O and original
/// paid products of that admitted package. `precheck_package_context` checks
/// both native pointers and the original PackageModelInput lineage before the
/// table borrows the SAME retained world. No cold world or observation is made.
#[implements("FR-226-AC-13")]
pub(super) fn prepare_package_points<'a>(
    context: (
        &'a crate::simulation::model::ModelSystem<'_>,
        &crate::simulation::model::ModelSimState,
        &fsl_semantics::model::observation::Observation,
    ),
    prepared: (
        &'a [super::package::PreparedSlot],
        &'a [crate::value::ProjectedClause],
        &'a [fsl_package_read::reader_protocol_projection::ReaderProtocolProjection],
    ),
    owner: &'a DiagnosticBudget,
    producers: &mut Producers<'_>,
    session: filament_eval::SessionLimits,
) -> Result<crate::value::PreparedDiagnosticPoints<'a>, super::native::Stop> {
    if !producers.shares_owner_with(owner) {
        return Err(point_fault(
            "package-points-share-the-request-producer-owner",
        ));
    }
    let (model, observed, observation) = context;
    let (world, _) = model
        .precheck_package_context((observed, observation))
        .map_err(|original| {
            super::native::Stop::Frame(fsl_foundation::diagnostic::DiagnosticFrameError::Fault(
                original,
            ))
        })?;
    let mut points = crate::value::PreparedDiagnosticPoints::prepare(
        crate::value::PreparedDiagnosticPointOwner::Package(world),
        owner,
    )
    .map_err(super::native::Stop::Frame)?;
    super::driver::work(owner, 1)?;
    let mut slots = prepared.0.iter();
    loop {
        super::driver::work(owner, 1)?;
        let Some(slot) = slots.next() else { break };
        add_package_projection_points(&mut points, &slot.projection, producers, session)?;
    }
    super::driver::work(owner, 1)?;
    let mut clauses = prepared.1.iter();
    loop {
        super::driver::work(owner, 1)?;
        let Some(clause) = clauses.next() else { break };
        add_package_projection_points(&mut points, clause.clause.projection(), producers, session)?;
    }
    visit_program_rows(owner, || prepared.2.iter(), &mut |projection| {
        add_package_projection_points(&mut points, projection, producers, session)
    })?;
    Ok(points)
}

/// Every called function body already occupies this original reader arena;
/// iterate its real indices rather than resolving equal locations or creating
/// separate callee projections. Unattributed nodes stay unattributed. A located
/// node with no genuine occurrence receives an absent occurrence row.
#[implements("FR-226-AC-13")]
fn add_package_projection_points<'a>(
    points: &mut crate::value::PreparedDiagnosticPoints<'a>,
    projection: &'a fsl_package_read::reader_protocol_projection::ReaderProtocolProjection,
    producers: &mut Producers<'_>,
    session: filament_eval::SessionLimits,
) -> Result<(), super::native::Stop> {
    use crate::simulation::model::ModelKeyError;

    let mut point_failure = None;
    let built = producers.construct_value(
        &mut |_ctx, _session, admission| {
            let mut index = 0usize;
            loop {
                admission
                    .work(1)
                    .map_err(|_| crate::simulation::protocol::history::admission::unwound())?;
                if projection.kind(index).is_none() {
                    return Ok(None);
                }
                if let Some(location) = projection.location(index) {
                    let occurrence = projection
                        .occurrence(index)
                        .map(|original| (original.node(), original.origin()));
                    if let Some((node, _)) = occurrence {
                        admission.retain_node_input(node).map_err(|_| {
                            crate::simulation::protocol::history::admission::unwound()
                        })?;
                    }
                    if let Err(original) =
                        points.push_package(projection, index, location, occurrence)
                    {
                        point_failure = Some(original);
                        return Err(
                            crate::simulation::protocol::history::admission::unwound().into()
                        );
                    }
                }
                index = index.checked_add(1).ok_or(ModelKeyError::SizeOverflow)?;
            }
        },
        session,
    );
    finish_point_construction(built, point_failure)
}

/// Prepare every actual source body the ORIGINAL Program can execute. This
/// extends the same root/import graph preparation used by raw native controls;
/// no copied body table or root-context guess is supplied by a replay subject.
/// Replicated role Until and all compensation stages retain their own bodies.
#[implements("FR-226-AC-13")]
pub(super) fn prepare_program_source_points<'a>(
    graph: &'a filament_checked::CheckedGraph,
    program: &super::super::program::Program<'a>,
    owner: &'a DiagnosticBudget,
    producers: &mut Producers<'_>,
    session: filament_eval::SessionLimits,
) -> Result<crate::value::PreparedDiagnosticPoints<'a>, super::native::Stop> {
    let mut points = prepare_source_points(graph, &[], owner, producers, session)?;
    visit_program_source_bodies(program, owner, &mut |body| {
        add_source_body_points(&mut points, graph, body, owner, producers, session)
    })?;
    Ok(points)
}

/// One original Program body schedule shared by point and native input-root
/// preparation. No duplicate body table or operand traversal is constructed.
#[implements("FR-226-AC-13")]
fn visit_program_source_bodies<'a>(
    program: &super::super::program::Program<'a>,
    owner: &DiagnosticBudget,
    add: &mut impl FnMut(&'a filament_checked::CheckedBody) -> Result<(), super::native::Stop>,
) -> Result<(), super::native::Stop> {
    use super::super::program::{
        ActivationGuard, Attempt, Capture, CaptureInitializer, Channel, ChannelKey, ChoiceGuard,
        Expression, Loop, LoopGuard, Message, Recommendation, Record, Related, RelatedEnds,
        Terminal,
    };

    // Original table references and source bodies are borrowed unchanged. Work
    // precedes acquisition and each next, including terminal empty advances.
    visit_program_rows::<_, _, super::native::Stop>(
        owner,
        || program.captures.iter(),
        &mut |capture: &Capture<'_>| match &capture.initializer {
            CaptureInitializer::Source(body) => add(body),
            CaptureInitializer::Package(_) => Err(source_program_point_fault()),
        },
    )?;
    super::driver::work(owner, 1)?;
    if let Some(activation) = &program.activation {
        match &activation.guard {
            Some(ActivationGuard::Source(body)) => add(body)?,
            Some(ActivationGuard::Package(_)) => return Err(source_program_point_fault()),
            None => {}
        }
    }
    visit_program_rows::<_, _, super::native::Stop>(
        owner,
        || program.attempts.values(),
        &mut |attempt: &Attempt<'_>| {
            if let Some(body) = attempt.constraint {
                add(body)?;
            }
            Ok(())
        },
    )?;
    visit_program_rows::<_, _, super::native::Stop>(
        owner,
        || program.recommendations.values(),
        &mut |recommendation: &Recommendation<'_>| {
            if let Some(body) = recommendation.constraint {
                add(body)?;
            }
            Ok(())
        },
    )?;
    visit_program_rows::<_, _, super::native::Stop>(
        owner,
        || program.loops.values(),
        &mut |repeated: &Loop<'_>| match &repeated.guard {
            LoopGuard::Source(body) => add(body),
            LoopGuard::Package => Err(source_program_point_fault()),
        },
    )?;
    visit_program_rows::<_, _, super::native::Stop>(
        owner,
        || program.choices.values(),
        &mut |choices: &Vec<(
            filament_checked::model::protocol::ProtocolNodeId,
            ChoiceGuard<'_>,
        )>| {
            visit_program_rows::<_, _, super::native::Stop>(
                owner,
                || choices.iter(),
                &mut |row: &(
                    filament_checked::model::protocol::ProtocolNodeId,
                    ChoiceGuard<'_>,
                )| match &row.1 {
                    ChoiceGuard::Source(body) => add(body),
                    ChoiceGuard::Package(_) => Err(source_program_point_fault()),
                },
            )
        },
    )?;
    visit_program_rows::<_, _, super::native::Stop>(
        owner,
        || program.checks.values().copied(),
        add,
    )?;
    visit_program_rows::<_, _, super::native::Stop>(
        owner,
        || program.events.values(),
        &mut |event: &Record<'_>| {
            if let Some(body) = event.constraint {
                add(body)?;
            }
            Ok(())
        },
    )?;
    visit_program_rows::<_, _, super::native::Stop>(
        owner,
        || program.related.values(),
        &mut |related: &Vec<Related<'_>>| {
            visit_program_rows::<_, _, super::native::Stop>(
                owner,
                || related.iter(),
                &mut |premise: &Related<'_>| match &premise.ends {
                    RelatedEnds::Source(bodies) => {
                        add(bodies[0])?;
                        add(bodies[1])
                    }
                    RelatedEnds::Package(_) => Err(source_program_point_fault()),
                },
            )
        },
    )?;
    visit_program_rows::<_, _, super::native::Stop>(
        owner,
        || program.messages.values(),
        &mut |message: &Message<'_>| {
            if let Some(body) = message.record.constraint {
                add(body)?;
            }
            Ok(())
        },
    )?;
    visit_program_rows::<_, _, super::native::Stop>(
        owner,
        || program.channels.iter(),
        &mut |channel: &Channel<'_>| match &channel.key {
            Some(ChannelKey::Source(body)) => add(body),
            Some(ChannelKey::Package { .. }) => Err(source_program_point_fault()),
            None => Ok(()),
        },
    )?;
    super::driver::work(owner, 1)?;
    if let Some(body) = program.finish.constraint {
        add(body)?;
    }
    super::driver::work(owner, 1)?;
    match &program.terminal {
        Terminal::SourceWhen(body) => add(body)?,
        Terminal::PackageWhen(_) => return Err(source_program_point_fault()),
        Terminal::None | Terminal::Any => {}
    }
    visit_stage_expressions(program, owner, &mut |expression| match expression {
        Expression::Source(body) => add(body),
        Expression::Package { .. } => Err(source_program_point_fault()),
    })
}

#[implements("FR-226-AC-13")]
fn visit_stage_expressions<'program, 'a, E: From<super::admission::ProjectionStop>>(
    program: &'program super::super::program::Program<'a>,
    owner: &DiagnosticBudget,
    visit: &mut impl FnMut(&'program super::super::program::Expression<'a>) -> Result<(), E>,
) -> Result<(), E> {
    use super::super::program::{Expression, Lifetime, Replicated, Template};

    visit_program_rows::<_, _, E>(
        owner,
        || program.replicated.iter(),
        &mut |role: &'program Replicated<'a>| match &role.lifetime {
            Lifetime::Until(expression) => visit(expression),
            Lifetime::Workflow | Lifetime::Scope => Ok(()),
        },
    )?;
    visit_program_rows::<_, _, E>(
        owner,
        || program.templates.iter(),
        &mut |template: &'program Template<'a>| {
            visit(&template.guard)?;
            visit_program_rows::<_, _, E>(
                owner,
                || template.registration.iter(),
                &mut |row: &'program (String, Expression<'a>)| visit(&row.1),
            )?;
            visit_program_rows::<_, _, E>(
                owner,
                || template.activation.iter(),
                &mut |row: &'program (String, Expression<'a>)| visit(&row.1),
            )?;
            visit(&template.retry)?;
            visit(&template.recover)
        },
    )
}

#[implements("FR-226-AC-13")]
fn visit_program_rows<T, I: Iterator<Item = T>, E: From<super::admission::ProjectionStop>>(
    owner: &DiagnosticBudget,
    original: impl FnOnce() -> I,
    visit: &mut impl FnMut(T) -> Result<(), E>,
) -> Result<(), E> {
    super::driver::work(owner, 1).map_err(E::from)?;
    let mut rows = original();
    loop {
        super::driver::work(owner, 1).map_err(E::from)?;
        let Some(row) = rows.next() else {
            return Ok(());
        };
        visit(row)?;
    }
}

#[implements("FR-226-AC-13")]
fn source_program_point_fault() -> super::native::Stop {
    point_fault("the-source-program-retains-source-expression-authority")
}

/// Original owned input-container LEN, never its allocator capacity. This
/// admits the actual borrowed container before diagnostic use; it performs no
/// allocation/copy and has no physical-reservation or shared-identity claim.
/// Actual borrowed data roots collected before the frontier. Registration
/// uses the SAME normal retention walker, not COPY hooks/promotion/adoption.
/// Distinct native roots are admitted separately; shared payload deduplication
/// belongs exclusively to that original ledger. These roots are only one
/// component of the actual kept baseline: field/point/origin-index roots are
/// supplied by their original owners. Borrowed prior-input world/type tables
/// are not cloned, censused or charged as new diagnostic parent allocations.
struct PreparedDataRoots<'data, 'owner> {
    owner: &'owner DiagnosticBudget,
    contracts: Vec<&'data std::sync::Arc<std::collections::BTreeSet<filament_exact::NodeKey>>>,
    references: Vec<&'data filament_exact::ObjectReference>,
    nodes: Vec<&'data filament_exact::NodeKey>,
    copied_nodes: Vec<filament_exact::NodeKey>,
    enum_members: Vec<&'data filament_semantic_value::enumeration::EnumMemberIndex>,
    values: Vec<&'data filament_exact::Value>,
    types: Vec<&'data filament_exact::ValueType>,
}

impl<'data, 'owner> PreparedDataRoots<'data, 'owner> {
    #[implements("FR-226-AC-13")]
    fn new(
        owner: &'owner DiagnosticBudget,
        producers: &Producers<'_>,
    ) -> Result<Self, super::native::Stop> {
        if !producers.shares_owner_with(owner) {
            return Err(point_fault(
                "prepared-data-shares-the-original-request-owner",
            ));
        }
        Ok(Self {
            owner,
            contracts: Vec::new(),
            references: Vec::new(),
            nodes: Vec::new(),
            copied_nodes: Vec::new(),
            enum_members: Vec::new(),
            values: Vec::new(),
            types: Vec::new(),
        })
    }

    #[implements("FR-226-AC-13")]
    fn contracts(
        &mut self,
        contracts: &'data std::sync::Arc<std::collections::BTreeSet<filament_exact::NodeKey>>,
        producers: &mut Producers<'_>,
    ) -> Result<(), super::native::Stop> {
        let owner = self.owner;
        super::driver::work(owner, 1)?;
        let mut held = self.contracts.iter();
        loop {
            super::driver::work(owner, 1)?;
            let Some(previous) = held.next() else { break };
            if std::sync::Arc::ptr_eq(previous, contracts) {
                return Ok(());
            }
        }
        producers.retain_contracts(contracts)?;
        field_setup_slot(owner, &mut self.contracts)?;
        self.contracts.push(contracts);
        Ok(())
    }

    #[implements("FR-226-AC-13")]
    fn reference(
        &mut self,
        reference: &'data filament_exact::ObjectReference,
        producers: &mut Producers<'_>,
    ) -> Result<(), super::native::Stop> {
        let owner = self.owner;
        super::driver::work(owner, 1)?;
        let mut held = self.references.iter();
        loop {
            super::driver::work(owner, 1)?;
            let Some(previous) = held.next() else { break };
            if std::ptr::eq(*previous, reference) {
                return Ok(());
            }
        }
        producers.retain_prepared_reference(reference)?;
        field_setup_slot(owner, &mut self.references)?;
        self.references.push(reference);
        Ok(())
    }

    #[implements("FR-226-AC-13")]
    fn node(
        &mut self,
        node: &'data filament_exact::NodeKey,
        producers: &mut Producers<'_>,
    ) -> Result<(), super::native::Stop> {
        let owner = self.owner;
        super::driver::work(owner, 1)?;
        let mut held = self.nodes.iter();
        loop {
            super::driver::work(owner, 1)?;
            let Some(previous) = held.next() else { break };
            // This deduplicates only the same borrowed root location. Native
            // backing sharing/admission remains exclusively ledger-owned.
            if std::ptr::eq(*previous, node) {
                return Ok(());
            }
        }
        producers.retain_prepared_node(node)?;
        field_setup_slot(owner, &mut self.nodes)?;
        self.nodes.push(node);
        Ok(())
    }

    /// The SAME facts that supplied the actual O self-reference universes.
    /// A successful paid facts product is retained beside that upper O;
    /// ordinary O instead borrows its original lower facts cache. Neither
    /// source declarations nor population-members names replace this owner.
    #[implements("FR-226-AC-13")]
    fn observation_facts(
        &mut self,
        facts: &'data fsl_semantics::model::observation::ModelFacts,
        producers: &mut Producers<'_>,
    ) -> Result<(), super::native::Stop> {
        let owner = self.owner;
        facts.try_for_each_node_with_work(
            &mut |units| {
                let units = usize::try_from(units).map_err(|_| point_overflow())?;
                super::driver::work(owner, units).map_err(super::native::Stop::Projection)
            },
            &mut |node| self.node(node, producers),
        )
    }

    /// Borrow exactly the already admitted original System.universes. No Vec
    /// or native reference is copied here. Each NEW setup reference slot and
    /// ledger pin is admitted by reference(); prior input buffers are not
    /// reinitialized by this borrowing traversal. Fresh recovery builders owe
    /// their actual new containers at their own construction sites.
    #[implements("FR-226-AC-13")]
    fn universes(
        &mut self,
        universes: &'data [Vec<filament_exact::ObjectReference>],
        producers: &mut Producers<'_>,
    ) -> Result<(), super::native::Stop> {
        let owner = self.owner;
        visit_program_rows::<_, _, super::native::Stop>(
            owner,
            || universes.iter(),
            &mut |universe: &Vec<filament_exact::ObjectReference>| {
                visit_program_rows(owner, || universe.iter(), &mut |reference| {
                    self.reference(reference, producers)
                })
            },
        )
    }

    #[implements("FR-226-AC-13")]
    /// The actual constructor has already admitted the reference payload and
    /// shared children. This immediate recovery caller lends only new baseline
    /// reference slots, never a generic borrowed-output adoption/paid marker.
    #[implements("FR-226-AC-13")]
    fn produced_universe_roots(
        &mut self,
        universes: &'data [Vec<filament_exact::ObjectReference>],
    ) -> Result<(), super::native::Stop> {
        let owner = self.owner;
        visit_program_rows::<_, _, super::native::Stop>(
            owner,
            || universes.iter(),
            &mut |universe: &Vec<filament_exact::ObjectReference>| {
                visit_program_rows::<_, _, super::native::Stop>(
                    owner,
                    || universe.iter(),
                    &mut |reference| {
                        field_setup_slot(owner, &mut self.references)?;
                        self.references.push(reference);
                        Ok(())
                    },
                )
            },
        )
    }

    fn value(
        &mut self,
        value: &'data filament_exact::Value,
        producers: &mut Producers<'_>,
    ) -> Result<(), super::native::Stop> {
        let owner = self.owner;
        // Exact repeated borrow of one original root, never an assertion that
        // different native wrappers have equal or shared payload storage.
        super::driver::work(owner, 1)?;
        let mut held = self.values.iter();
        loop {
            super::driver::work(owner, 1)?;
            let Some(previous) = held.next() else { break };
            if std::ptr::eq(*previous, value) {
                return Ok(());
            }
        }
        producers.retain_prepared_value(value)?;
        field_setup_slot(owner, &mut self.values)?;
        self.values.push(value);
        Ok(())
    }

    #[implements("FR-226-AC-13")]
    fn value_type(
        &mut self,
        value: &'data filament_exact::ValueType,
        producers: &mut Producers<'_>,
    ) -> Result<(), super::native::Stop> {
        let owner = self.owner;
        super::driver::work(owner, 1)?;
        let mut held = self.types.iter();
        loop {
            super::driver::work(owner, 1)?;
            let Some(previous) = held.next() else { break };
            if std::ptr::eq(*previous, value) {
                return Ok(());
            }
        }
        producers.retain_prepared_type(value)?;
        field_setup_slot(owner, &mut self.types)?;
        self.types.push(value);
        Ok(())
    }

    /// Actual owned Program inputs, including independently copied slot and
    /// event descriptors and each original selected-contract allocation.
    #[implements("FR-226-AC-13")]
    fn program(
        &mut self,
        program: &'data super::super::program::Program<'_>,
        producers: &mut Producers<'_>,
    ) -> Result<(), super::native::Stop> {
        use super::super::program::{Attempt, Message, Recommendation, Record, Template};
        let owner = self.owner;
        visit_program_rows(
            owner,
            || program.package_binder_keys.iter().map(Option::as_ref),
            &mut |key| {
                if let Some(key) = key {
                    self.node(key, producers)?;
                }
                Ok::<_, super::native::Stop>(())
            },
        )?;
        program.try_for_each_binder_type_with_work(
            &mut |units| {
                let units = usize::try_from(units).map_err(|_| point_overflow())?;
                super::driver::work(owner, units).map_err(super::native::Stop::Projection)
            },
            &mut |value_type| self.value_type(value_type, producers),
        )?;
        visit_program_rows(
            owner,
            || program.attempts.values(),
            &mut |attempt: &Attempt<'_>| self.contracts(&attempt.contracts, producers),
        )?;
        visit_program_rows(
            owner,
            || program.recommendations.values(),
            &mut |recommendation: &Recommendation<'_>| {
                self.contracts(&recommendation.contracts, producers)
            },
        )?;
        visit_program_rows(owner, || program.events.values(), &mut |record: &Record<
            '_,
        >| {
            self.value_type(&record.record_type, producers)
        })?;
        visit_program_rows(
            owner,
            || program.messages.values(),
            &mut |message: &Message<'_>| self.value_type(&message.record.record_type, producers),
        )?;
        self.value_type(&program.finish.binder.1, producers)?;
        if let Some(activation) = &program.activation {
            self.value_type(&activation.record_type, producers)?;
        }
        visit_program_rows(
            owner,
            || program.templates.iter(),
            &mut |template: &Template<'_>| {
                self.value_type(&template.trigger, producers)?;
                self.value_type(&template.attempt_type, producers)?;
                self.value_type(&template.recovery_type, producers)
            },
        )?;
        if !program.package_binder_keys.is_empty() {
            visit_stage_expressions::<super::native::Stop>(program, owner, &mut |expression| {
                if let super::super::program::Expression::Package { binder_keys, .. } = expression {
                    visit_program_rows(owner, || binder_keys.iter(), &mut |node| {
                        self.node(node, producers)
                    })?;
                }
                Ok(())
            })?;
        }
        Ok(())
    }

    /// Original graph bodies plus Program-only bodies, using the SAME
    /// admitted owner graph list already bound by native point preparation.
    #[implements("FR-226-AC-13")]
    fn source_inputs(
        &mut self,
        points: &crate::value::PreparedDiagnosticPoints<'data>,
        program: &'data super::super::program::Program<'data>,
        producers: &mut Producers<'_>,
    ) -> Result<(), super::native::Stop> {
        let owner = self.owner;
        let mut graph_index = 0usize;
        loop {
            super::driver::work(owner, 1)?;
            let Some(graph) = points.source_graph(graph_index) else {
                break;
            };
            let mut function_index = 0usize;
            loop {
                super::driver::work(owner, 1)?;
                let Some(function) = graph.functions().function_state(function_index) else {
                    break;
                };
                self.source_body(function.body().body(), producers)?;
                function_index = function_index.checked_add(1).ok_or_else(point_overflow)?;
            }
            visit_program_rows(
                owner,
                || graph.state_clauses().iter(),
                &mut |clause: &filament_checked::model::state_clause::CheckedStateClause| {
                    self.source_body(clause.body(), producers)
                },
            )?;
            visit_program_rows::<_, _, super::native::Stop>(
                owner,
                || graph.operation_clauses().iter(),
                &mut |clause: &filament_checked::model::operation_clause::CheckedOperationClause| {
                    self.source_body(clause.body(), producers)?;
                    Ok(())
                },
            )?;
            graph_index = graph_index.checked_add(1).ok_or_else(point_overflow)?;
        }
        visit_program_source_bodies(program, owner, &mut |body| {
            self.source_body(body, producers)
        })?;
        self.program(program, producers)
    }

    /// Original selected protocol selector/binder nodes used by the actual
    /// Source frame path. This is one retained source table, never a census of
    /// the upstream world or a reconstruction from names/semantic equality.
    #[implements("FR-226-AC-13")]
    fn source_protocol_keys(
        &mut self,
        keys: &'data filament_checked::model::protocol::CheckedProtocolNodeKeys,
        producers: &mut Producers<'_>,
    ) -> Result<(), super::native::Stop> {
        let owner = self.owner;
        if let Some(clause) = &keys.clause() {
            self.node(clause, producers)?;
        }
        if let Some(terminal) = &keys.terminal() {
            self.node(terminal, producers)?;
        }
        visit_program_rows(owner, || keys.nodes().values(), &mut |node| {
            self.node(node, producers)
        })?;
        visit_program_rows(owner, || keys.channels().values(), &mut |node| {
            self.node(node, producers)
        })?;
        visit_program_rows(owner, || keys.roles().values(), &mut |node| {
            self.node(node, producers)
        })?;
        visit_program_rows(owner, || keys.compensations().values(), &mut |node| {
            self.node(node, producers)
        })?;
        super::driver::work(owner, 1)?;
        let mut binders = keys.binders().iter();
        loop {
            super::driver::work(owner, 1)?;
            let Some(binder) = binders.next() else {
                break;
            };
            self.node(binder.node(), producers)?;
            self.node(binder.semantic_type(), producers)?;
        }
        super::driver::work(owner, 1)?;
        let mut expressions = keys.expressions().iter();
        loop {
            super::driver::work(owner, 1)?;
            let Some(expression) = expressions.next() else {
                return Ok(());
            };
            super::driver::work(owner, 1)?;
            let mut binders = expression.binders().iter();
            loop {
                super::driver::work(owner, 1)?;
                let Some(binder) = binders.next() else {
                    break;
                };
                self.node(binder.node(), producers)?;
                self.node(binder.semantic_type(), producers)?;
            }
        }
    }

    /// Inspect the ACTUAL evaluator view, whose scalar/text clones can own
    /// buffers distinct from the equal source-bearing FSL nodes. No source
    /// arena values are substituted for the native Machine's real inputs.
    #[implements("FR-226-AC-13")]
    fn source_body(
        &mut self,
        body: &'data filament_checked::CheckedBody,
        producers: &mut Producers<'_>,
    ) -> Result<(), super::native::Stop> {
        let owner = self.owner;
        body.try_for_each_node_with_work(
            &mut |units| {
                let units = usize::try_from(units).map_err(|_| point_overflow())?;
                super::driver::work(owner, units).map_err(super::native::Stop::Projection)
            },
            &mut |node| {
                self.value_type(node.value_type(), producers)?;
                if let filament_checked::NodeKind::Literal(literal) = node.kind() {
                    self.value(&literal.0, producers)?;
                }
                Ok(())
            },
        )
    }
}

#[cfg(test)]
mod setup_tests;

#[cfg(test)]
mod factory_tests;
