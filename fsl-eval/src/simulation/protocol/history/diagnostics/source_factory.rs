// SPDX-License-Identifier: AGPL-3.0-or-later
//! Actual by-move Source setup and serial native OVER/frontier integration.

use filament_checked::model::protocol::CheckedProtocol;
use ix_trace_rs::implements;

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

use filament_checked::model::protocol::ProtocolNodeId;
use filament_eval::SessionLimits;
use filament_exact::{NodeKey, ObjectReference, Origin, Value};
use filament_semantic_value::identity_limits::IdentityLimits;
use filament_semantic_value::memory::MemoryModelName;
use fsl_foundation::budget::{
    DiagnosticBudget, DiagnosticContextUnavailable, DiagnosticProjectionError, DiagnosticStop,
};
use fsl_foundation::diagnostic::DiagnosticEvaluation;
use fsl_semantics::model::object_environment::ReferenceOrigins;

use super::super::admission::ProjectionStop;
use super::super::driver::{self, Completion};
use super::super::entry;
use super::super::native::{self, Expressions, Native};
use super::super::producer::{Producers, Site};
use super::super::source::Source;
use super::super::values::{BaselineRoots, ValueConstructionStop};
use super::{
    field_setup_slot, point_fault, prepare_program_source_points, prepare_wire_points,
    visit_program_rows, LoadBufferingDiagnostics, PreparedDataRoots, PreparedFieldProducts,
    SetupStop,
};
use crate::simulation::expansion::ExpansionStop;
use crate::simulation::model::{BoundedDomain, DiagnosticValueBuild, ModelEvaluator, ModelSystem};
use crate::simulation::protocol::package_program::PackageProtocolProgram;
use crate::simulation::protocol::program::Program;
use crate::simulation::protocol::{MemoryModel, ProtocolRefusal, ProtocolSystem};

/// A stack borrow, never another owning program/model/result or authority
/// witness. The actual System remains alive around native execution, including
/// its original memory model and resources unused by independent diagnostics.
pub(super) struct FactoryInputs<'r, 'a> {
    pub(super) model: &'r ModelSystem<'a>,
    pub(super) evaluator: &'a dyn ModelEvaluator,
    pub(super) protocol: Option<&'a CheckedProtocol>,
    pub(super) protocol_name: &'r str,
    pub(super) program: &'r Program<'a>,
    pub(super) package_program: Option<&'r PackageProtocolProgram<'a>>,
    pub(super) over_values: &'r BoundedDomain,
    pub(super) selected_over_population: Option<usize>,
    pub(super) universes: &'r [Vec<ObjectReference>],
    pub(super) max_live_instances: u64,
    pub(super) governing: &'r BTreeMap<ProtocolNodeId, MemoryModelName>,
    pub(super) delivery_reads: Option<&'r BTreeSet<String>>,
    pub(super) message_reads: Option<&'r BTreeSet<String>>,
}

impl<'r, 'a> FactoryInputs<'r, 'a> {
    #[implements("FR-226-AC-13")]
    pub(super) fn system<M: MemoryModel>(system: &'r ProtocolSystem<'a, M>) -> Self {
        Self {
            model: &system.model,
            evaluator: system.evaluator,
            protocol: system.protocol,
            protocol_name: &system.protocol_name,
            program: &system.program,
            package_program: system.package_program.as_ref(),
            over_values: &system.over_values,
            selected_over_population: system.selected_over_population,
            universes: &system.universes,
            max_live_instances: system.max_live_instances,
            governing: &system.governing,
            delivery_reads: system.delivery_reads.as_ref(),
            message_reads: system.message_reads.as_ref(),
        }
    }

    #[implements("FR-125-AC-9")]
    pub(super) fn selected_diagnostic_over(
        &self,
    ) -> Result<Option<(&filament_checked::key::DeclarationKey, &ObjectReference)>, ProtocolRefusal>
    {
        crate::simulation::protocol::preparation::selected_diagnostic_over(
            self.model,
            self.over_values,
            self.selected_over_population,
        )
    }
}

// Keep the ORIGINAL completion on any later point-column/keeper invariant
// refusal. This private operational tuple does not replace the shared stream,
// cause or verdict types. No original validated prefix is dropped after a stop.
pub(super) type Production<Where> =
    Result<(Completion, Option<Where>), (Box<SetupStop>, Option<Box<Completion>>, Option<Where>)>;

impl<'owner> LoadBufferingDiagnostics<'owner> {
    /// Both actual native routes use the same pre-admitted final indexed
    /// moves. Retain original completion/prefix on a later alignment failure.
    #[implements("FR-226-AC-13")]
    pub(super) fn finish_native_production<Where>(
        &self,
        completion: Completion,
        wire: &mut super::PreparedWirePoints<'_, '_, Where>,
        output_slot: usize,
    ) -> Production<Where> {
        let at = match wire.take_selected() {
            Ok(at) => at,
            Err(original) => {
                return Err((
                    Box::new(SetupStop::native(native::Stop::Frame(original))),
                    Some(Box::new(completion)),
                    None,
                ));
            }
        };
        let node = match wire.take_selected_node() {
            Ok(node) => node,
            Err(original) => {
                return Err((
                    Box::new(SetupStop::native(native::Stop::Frame(original))),
                    Some(Box::new(completion)),
                    at,
                ));
            }
        };
        if let Err(original) = self.finish_report_point_slot(output_slot, node) {
            return Err((
                Box::new(SetupStop::native(native::Stop::Frame(original))),
                Some(Box::new(completion)),
                at,
            ));
        }
        Ok((completion, at))
    }

    /// Consume the original source or package system through its route's native
    /// products and the shared diagnostic setup. `project` prepares only the
    /// result format's point column before the frontier.
    #[allow(
        clippy::result_large_err,
        reason = "Move the exact original completion and point back on refusal without allocation after a stop"
    )]
    #[implements("FR-226-AC-13")]
    #[cfg(test)]
    pub(super) fn run_system<Where, M: MemoryModel>(
        &self,
        system: ProtocolSystem<'_, M>,
        identity: IdentityLimits,
        session: SessionLimits,
        project: &mut impl FnMut(
            &NodeKey,
            &Origin,
            &DiagnosticBudget,
        ) -> Result<Where, DiagnosticProjectionError>,
    ) -> Production<Where> {
        self.run_system_using(
            system,
            identity,
            session,
            project,
            (
                &mut |_| Ok::<(), fsl_foundation::budget::BudgetStop>(()),
                &mut None,
            ),
        )
    }

    /// Prepare the original consuming output token after checking cached native
    /// errors and context availability, before fallible model or frontier setup.
    /// The callback is the owning result format's storage entry, never H or VM
    /// execution. Empty endpoint/OVER controls never invoke it.
    #[allow(
        clippy::result_large_err,
        reason = "Move original completion and output token after a stop without allocating"
    )]
    #[implements("FR-226-AC-13", "FR-226-AC-15")]
    pub(super) fn run_system_with_output<Where, M: MemoryModel, Output>(
        &self,
        system: ProtocolSystem<'_, M>,
        identity: IdentityLimits,
        session: SessionLimits,
        project: &mut impl FnMut(
            &NodeKey,
            &Origin,
            &DiagnosticBudget,
        ) -> Result<Where, DiagnosticProjectionError>,
        prepare: &mut impl FnMut(
            &DiagnosticBudget,
        ) -> Result<Output, fsl_foundation::budget::BudgetStop>,
    ) -> (Production<Where>, Option<Output>) {
        let mut output = None;
        let result =
            self.run_system_using(system, identity, session, project, (prepare, &mut output));
        (result, output)
    }

    #[allow(
        clippy::result_large_err,
        reason = "The original production preserves native stopped records by move"
    )]
    #[implements("FR-226-AC-13")]
    fn run_system_using<Where, M: MemoryModel, Output>(
        &self,
        mut system: ProtocolSystem<'_, M>,
        identity: IdentityLimits,
        session: SessionLimits,
        project: &mut impl FnMut(
            &NodeKey,
            &Origin,
            &DiagnosticBudget,
        ) -> Result<Where, DiagnosticProjectionError>,
        output: (
            &mut impl FnMut(&DiagnosticBudget) -> Result<Output, fsl_foundation::budget::BudgetStop>,
            &mut Option<Output>,
        ),
    ) -> Production<Where> {
        let source = system.protocol.is_some();
        if !source && system.package_program.is_none() {
            return Err(before(point_fault(
                "the-package-factory-receives-its-original-package-system",
            )));
        }
        // These two actual original owners prove an empty relation independently
        // of O. Do not construct a diagnostic model, point, meter or baseline.
        if !entry::has_endpoints(&system.program) || system.over_values.len() == 0 {
            return Ok((complete(), None));
        }
        if matches!(system.model.prepared_precheck_state(), Some(None)) {
            return Ok((context_unavailable(), None));
        }
        let mut producers = self.producers.borrow_mut();
        // An already produced original native failure precedes any later
        // context-holder admission/cancellation. The real cache owner moves it.
        if matches!(system.model.prepared_precheck_context(), Some(Err(_))) {
            return match native::prepare_precheck_observation(
                &mut system.model,
                &mut producers,
                session,
            ) {
                Err(original) => Err(before(original)),
                Ok(()) => Err(before(if source {
                    source_invariant("the-original-failed-o-cache-is-moved-by-its-native-owner")
                } else {
                    point_fault("the-original-failed-o-cache-is-moved-by-its-native-owner")
                })),
            };
        }
        if matches!(system.model.prepared_precheck_context(), Some(Ok(None))) {
            return Ok((context_unavailable(), None));
        }
        // The original route, endpoints/OVER domain and usable context have
        // been checked. Reserve the shared envelope before native factory
        // setup can return a point-bearing stop; downstream factories reuse
        // this one token for an early stop or the completed stream.
        *output.1 = Some((output.0)(self.owner).map_err(|original| {
            before(native::Stop::Projection(ProjectionStop::Owned(original)))
        })?);
        let (model, field_products) = self
            .prepare_native_factory_model(system.model, &mut producers, session)
            .map_err(before)?;
        system.model = model;
        if source {
            self.run_source_inputs_using(
                FactoryInputs::system(&system),
                &field_products,
                &mut producers,
                identity,
                session,
                project,
                |data, universes, producers| data.universes(universes, producers),
            )
        } else {
            self.run_package_inputs_using(
                FactoryInputs::system(&system),
                &field_products,
                &mut producers,
                identity,
                session,
                project,
                |data, universes, producers| data.universes(universes, producers),
            )
        }
    }
    /// Execute the same actual factory core while its constructor owner stays
    /// alive in the caller. The view only borrows already-produced inputs.
    #[allow(
        clippy::result_large_err,
        clippy::too_many_arguments,
        reason = "Lend original owner products without allocating a new execution carrier"
    )]
    #[implements("FR-226-AC-13")]
    pub(super) fn run_source_inputs_using<Where>(
        &self,
        system: FactoryInputs<'_, '_>,
        field_products: &PreparedFieldProducts<'_>,
        producers: &mut Producers<'owner>,
        identity: IdentityLimits,
        session: SessionLimits,
        project: &mut impl FnMut(
            &NodeKey,
            &Origin,
            &DiagnosticBudget,
        ) -> Result<Where, DiagnosticProjectionError>,
        prepare_universe_roots: impl for<'data> FnOnce(
            &mut PreparedDataRoots<'data, 'owner>,
            &'data [Vec<filament_exact::ObjectReference>],
            &mut Producers<'owner>,
        ) -> Result<(), native::Stop>,
    ) -> Production<Where> {
        let Some(protocol) = system.protocol else {
            return Err(before(source_invariant(
                "the-source-factory-receives-the-original-source-system",
            )));
        };
        let (observed, observation) = match system.model.prepared_precheck_context() {
            Some(Ok(Some(context))) => context,
            Some(Ok(None)) => return Ok((context_unavailable(), None)),
            None | Some(Err(_)) => {
                return Err(before(source_invariant(
                    "the-original-context-constructor-publishes-its-success-or-moves-its-error",
                )))
            }
        };
        let source = system.model.source_package().ok_or_else(|| {
            before(source_invariant(
                "the-source-system-retains-its-original-source-package",
            ))
        })?;
        let keys = source
            .checked()
            .diagnostic_protocol_keys_with_work(system.protocol_name, &mut |units| {
                source_work(self.owner, units)
            })
            .map_err(before)?
            .ok_or_else(|| {
                before(source_invariant(
                    "the-original-source-protocol-retains-its-lowered-key-table",
                ))
            })?;
        let points = prepare_program_source_points(
            source.checked(),
            system.program,
            self.owner,
            producers,
            session,
        )
        .map_err(before)?;
        let mut wire = prepare_wire_points(&points, self.owner, project)
            .map_err(|original| (Box::new(original), None, None))?;
        let mut data = PreparedDataRoots::new(self.owner, producers).map_err(before)?;
        data.source_inputs(&points, system.program, producers)
            .map_err(before)?;
        data.source_protocol_keys(keys, producers).map_err(before)?;
        prepare_universe_roots(&mut data, system.universes, producers).map_err(before)?;
        // The successful O and this exact original facts product share their
        // native Universe NodeKey backings. Keep those existing roots through
        // normal same-ledger input registration, then lend them for GC. The
        // actual paid facts product was moved beside O before publication;
        // an ordinary O retains its original lower facts cache instead.
        let facts = match system.model.prepared_precheck_observation_facts() {
            Some(Ok(facts)) => facts,
            None | Some(Err(_)) => {
                return Err(before(source_invariant(
                    "the-successful-original-o-retains-the-facts-that-created-its-universes",
                )))
            }
        };
        data.observation_facts(facts, producers).map_err(before)?;
        // Only actual origin metadata roots are acquired. Borrowing this O
        // does not clone/census the upstream ObjectClosure/world/type table.
        producers
            .retain_origin_environment(&observation.environment)
            .map_err(|original| before(native::Stop::Projection(original)))?;
        let fields = field_products
            .references()
            .map_err(|original| before(native::Stop::Projection(original)))?;
        let mut origin_indices = Vec::new();
        let mut origin_writes = Vec::new();
        if let Some((indices, writes)) = observed.origin_custody() {
            field_setup_slot(self.owner, &mut origin_indices)
                .map_err(|original| before(native::Stop::Projection(original)))?;
            origin_indices.push(indices);
            if let Some(writes) = writes {
                field_setup_slot(self.owner, &mut origin_writes)
                    .map_err(|original| before(native::Stop::Projection(original)))?;
                origin_writes.push(writes);
            }
        }
        let mut environments = Vec::new();
        field_setup_slot(self.owner, &mut environments)
            .map_err(|original| before(native::Stop::Projection(original)))?;
        environments.push(&observation.environment);
        // The actual retained first state also owns the shared population,
        // object and object-key parents kept by the original first-product
        // continuation. Baseline marking lends that SAME state; it neither
        // clones a parent nor admits an upstream payload through liveness.
        let mut states = Vec::new();
        field_setup_slot(self.owner, &mut states)
            .map_err(|original| before(native::Stop::Projection(original)))?;
        states.push(observed.state());
        driver::work(self.owner, 1)
            .map_err(|original| before(native::Stop::Projection(original)))?;
        let declaration = system
            .selected_diagnostic_over()
            .map_err(|original| before(native::Stop::Invariant(original)))?
            .map(|(declaration, _original_reference)| declaration);
        let borrowed_population = match (declaration, observed.origin_custody()) {
            (Some(declaration), Some((indices, _))) => indices
                .population_node_with_work(declaration, &mut |units| source_work(self.owner, units))
                .map_err(before)?,
            _ => None,
        };
        let generated_population = match (declaration, borrowed_population) {
            (Some(declaration), None) => Some(
                mint_source_population(declaration, self.owner, producers, session)
                    .map_err(before)?,
            ),
            _ => None,
        };
        let population = borrowed_population.or(generated_population.as_ref());
        let output_slot = self.prepare_report_point_slot().map_err(before)?;
        let completion = {
            // Surviving earlier report points remain roots of THIS request.
            // These actual strong keepers are borrowed until native collection
            // completes, then released before moving the new selected keeper.
            let published = self.published_point_nodes.borrow();
            let mut nodes = Vec::new();
            for keepers in [&wire.nodes, &*published] {
                visit_program_rows::<_, _, native::Stop>(
                    self.owner,
                    || keepers.iter().map(Option::as_ref),
                    &mut |node| {
                        if let Some(node) = node {
                            field_setup_slot(self.owner, &mut nodes)?;
                            nodes.push(node);
                        }
                        Ok(())
                    },
                )
                .map_err(before)?;
            }
            visit_program_rows::<_, _, native::Stop>(
                self.owner,
                || data.nodes.iter().copied(),
                &mut |node: &filament_exact::NodeKey| {
                    field_setup_slot(self.owner, &mut nodes)?;
                    nodes.push(node);
                    Ok(())
                },
            )
            .map_err(before)?;
            if let Some(population) = population {
                field_setup_slot(self.owner, &mut nodes)
                    .map_err(|original| before(native::Stop::Projection(original)))?;
                nodes.push(population);
            }
            let baseline = BaselineRoots {
                // Source Machine enum indexes are original borrowed refs
                // (evaluate.rs Machine/Imported fields), not a new index
                // owner cloned by the H setup. Bare preparation separately
                // roots the actual CheckedEquality outgoing index owners.
                enum_members: &[],
                contracts: &data.contracts,
                references: &data.references,
                origin_indices: &origin_indices,
                origin_writes: &origin_writes,
                origin_environments: &environments,
                states: &states,
                fields: &fields,
                values: &data.values,
                types: &data.types,
                nodes: &nodes,
                // Source setup has no separate standalone ReferenceOrigins
                // inputs: actual O/custody products and live producers own them.
                origins: &[],
            };
            let native = Native {
                model: system.model,
                observed,
                observation,
                program: system.program,
                universes: system.universes,
                max_live_instances: system.max_live_instances,
                governing: system.governing,
                delivery_reads: system.delivery_reads,
                message_reads: system.message_reads,
                protocol: Some(protocol),
                expressions: Expressions::Source(Source {
                    evaluator: system.evaluator,
                    keys,
                    observation: &observation.environment,
                    session,
                    identity,
                    owner: self.owner,
                }),
                owner: self.owner,
                points: &points,
                identity,
                baseline: &baseline,
            };
            run_stored_over(&native, system.over_values, population, producers)
        };
        self.finish_native_production(completion, &mut wire, output_slot)
    }
}

#[implements("FR-226-AC-13")]
pub(super) fn run_stored_over(
    native: &Native<'_, '_, '_>,
    domain: &crate::simulation::model::BoundedDomain,
    population: Option<&NodeKey>,
    producers: &mut Producers<'_>,
) -> Completion {
    let producers = RefCell::new(producers);
    let warnings = RefCell::new(Vec::new());
    let first = RefCell::new(None);
    let construct_origins = |raw| {
        // This belongs to the NEXT original OVER choice, before Native entry.
        // Its unlocated metadata failure must not inherit a prior selection.
        native.points.clear_invocation();
        match producers.borrow_mut().construct_origins(raw) {
            Ok(origins) => Ok(origins),
            Err(original) => {
                remember(&first, driver::Stop::Projection(original));
                Err(unwind())
            }
        }
    };
    let construct_value = |build: &mut DiagnosticValueBuild<'_>| {
        native.points.clear_invocation();
        match producers
            .borrow_mut()
            .construct_value(build, native.session())
        {
            Ok(value) => Ok(value),
            Err(ValueConstructionStop::Projection(original)) => {
                remember(&first, driver::Stop::Projection(original));
                Err(unwind())
            }
            Err(ValueConstructionStop::Expansion(original)) => Err(original),
        }
    };
    let visitor = |value, origins: ReferenceOrigins, candidates: &mut _| {
        let mut producers = producers.borrow_mut();
        let built = (|| {
            let origins = match population {
                Some(population) => {
                    if !matches!(&value, Value::Reference(_)) || !origins.is_empty() {
                        return Err(source_invariant(
                            "the-original-bound-reference-over-has-only-its-validated-selected-population",
                        ));
                    }
                    producers.receiver_origins(population)?
                }
                None => origins,
            };
            let over = producers.promote_choice(Site::Over, value, origins, &[])?;
            Ok(over)
        })();
        let over = match built {
            Ok(over) => over,
            Err(original) => {
                remember(&first, driver::Stop::native(original));
                return Err(unwind());
            }
        };
        match entry::run_into(
            native,
            over,
            &mut producers,
            candidates,
            &mut warnings.borrow_mut(),
        ) {
            Ok(()) => Ok(()),
            Err(original) => {
                remember(&first, original);
                Err(unwind())
            }
        }
    };
    let mut candidates = native.model.budget();
    let result = native.model.visit_diagnostic_over_values_with_counter(
        domain,
        &mut candidates,
        &construct_origins,
        &construct_value,
        &visitor,
    );
    let mut stop = first.into_inner().or_else(|| {
        result
            .err()
            .map(|original| driver::Stop::native(native::Stop::Expansion(original)))
    });
    if let Some(cause) = native.model.take_diagnostic_stop() {
        // This exact original model cause precedes its later unwind marker.
        // Preserve BOTH genuine native point fields by move if that marker
        // already owns them; wire Where uses the same final selected column.
        let (location, locus) = match stop.take() {
            Some(driver::Stop::Native(original)) => match *original {
                native::Stop::Evaluation(evaluation) => match *evaluation {
                    DiagnosticEvaluation::Stopped {
                        location, locus, ..
                    } => (location, locus),
                    _ => (None, None),
                },
                _ => (None, None),
            },
            _ => (None, None),
        };
        stop = Some(driver::Stop::native(native::Stop::evaluation(
            DiagnosticEvaluation::Stopped {
                cause,
                location,
                locus,
            },
        )));
    }
    Completion {
        warnings: warnings.into_inner(),
        stop,
    }
}

#[implements("FR-226-AC-13")]
fn mint_source_population(
    declaration: &filament_checked::key::DeclarationKey,
    owner: &DiagnosticBudget,
    producers: &mut Producers<'_>,
    session: SessionLimits,
) -> Result<NodeKey, native::Stop> {
    use crate::simulation::model::{ModelKeyError, ModelKeyExpansionError};
    use filament_exact::{InvalidNodeKey, NodeKeyConstructionError};
    use fsl_foundation::diagnostic::EncodingRefusal;

    source_work(owner, 1)?;
    let view =
        fsl_semantics::model::key::population_node_identity(declaration).map_err(|original| {
            match original {
                InvalidNodeKey::Allocation { requested } => {
                    native::Stop::Projection(ProjectionStop::Native(ModelKeyError::Encoding(
                        EncodingRefusal::Allocation { requested },
                    )))
                }
                InvalidNodeKey::EmptyPackage
                | InvalidNodeKey::EmptyPath
                | InvalidNodeKey::OrdinalOutOfRange => source_invariant(
                    "the-original-admitted-source-population-has-a-valid-native-identity",
                ),
            }
        })?;
    let mut node = None;
    let mut shape_failure = None;
    let built = producers.construct_value(
        &mut |_, _, admission| {
            let result = view.try_to_node_key_prepared_with(
                admission,
                &mut |original| -> ModelKeyExpansionError {
                    match original {
                        NodeKeyConstructionError::Policy(_) => crate::simulation::protocol::history::admission::unwound().into(),
                        NodeKeyConstructionError::Construction(InvalidNodeKey::Allocation { requested }) => {
                            ModelKeyError::Encoding(EncodingRefusal::Allocation { requested }).into()
                        }
                        NodeKeyConstructionError::Construction(
                            InvalidNodeKey::EmptyPackage | InvalidNodeKey::EmptyPath | InvalidNodeKey::OrdinalOutOfRange,
                        ) => {
                            shape_failure = Some(source_invariant(
                                "the-original-admitted-source-population-mint-preserves-its-validated-shape",
                            ));
                            crate::simulation::protocol::history::admission::unwound().into()
                        }
                    }
                },
                &mut || ModelKeyExpansionError::Key(ModelKeyError::SizeOverflow),
            );
            match result {
                Ok(created) => node = Some(created),
                Err(original) => return Err(original),
            }
            Ok(None)
        },
        session,
    );
    // An actual first owner error precedes generic unwind. Only a closed
    // invalid shape of this already-admitted constant-path/ordinal source
    // mint is its producer invariant; physical Allocation remains original.
    match built {
        Err(ValueConstructionStop::Projection(original)) => match (original, shape_failure) {
            (
                ProjectionStop::Native(ModelKeyError::Unsupported(
                    crate::simulation::protocol::history::admission::UNWOUND,
                )),
                Some(original),
            ) => Err(original),
            (original, _) => Err(native::Stop::Projection(original)),
        },
        Err(ValueConstructionStop::Expansion(original)) => Err(native::Stop::Expansion(original)),
        Ok(None) => node.ok_or_else(|| {
            source_invariant("the-controlled-original-source-population-constructor-runs-once")
        }),
        Ok(Some(_)) => Err(source_invariant(
            "source-population-metadata-construction-returns-no-runtime-value",
        )),
    }
}

#[implements("FR-226-AC-13")]
fn remember(first: &RefCell<Option<driver::Stop>>, original: driver::Stop) {
    let mut held = first.borrow_mut();
    if held.is_none() {
        *held = Some(original);
    }
}
#[implements("FR-226-AC-13")]
fn source_work(owner: &DiagnosticBudget, units: u64) -> Result<(), native::Stop> {
    owner
        .bounds()
        .poll()
        .map_err(fsl_foundation::budget::BudgetStop::from)
        .map_err(|original| native::Stop::Projection(ProjectionStop::Owned(original)))
}
#[implements("FR-226-AC-13")]
fn source_invariant(invariant: &'static str) -> native::Stop {
    native::Stop::Invariant(ProtocolRefusal::fault(invariant))
}
#[implements("FR-226-AC-13")]
pub(super) fn before<Where>(
    original: native::Stop,
) -> (Box<SetupStop>, Option<Box<Completion>>, Option<Where>) {
    (Box::new(SetupStop::native(original)), None, None)
}
#[implements("FR-226-AC-13")]
pub(super) fn complete() -> Completion {
    Completion {
        warnings: Vec::new(),
        stop: None,
    }
}
#[implements("FR-226-AC-13")]
pub(super) fn context_unavailable() -> Completion {
    Completion {
        warnings: Vec::new(),
        stop: Some(driver::Stop::native(native::Stop::evaluation(
            DiagnosticEvaluation::Stopped {
                cause: DiagnosticStop::ContextUnavailable(
                    DiagnosticContextUnavailable::RequiredProducerContextUnavailable,
                ),
                location: None,
                locus: None,
            },
        ))),
    }
}
#[implements("FR-226-AC-13")]
fn unwind() -> ExpansionStop {
    ExpansionStop {
        cause: crate::simulation::model::EXHAUSTED,
        limit: None,
        allocation_requested: None,
    }
}
