// SPDX-License-Identifier: AGPL-3.0-or-later
//! Actual by-move strict-package setup over its original retained first O.

use ix_trace_rs::implements;

use filament_eval::SessionLimits;
use filament_exact::{NodeKey, Origin};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_foundation::budget::{DiagnosticBudget, DiagnosticProjectionError};

use super::super::admission::ProjectionStop;
use super::super::entry;
use super::super::native::{self, Expressions, Native};
use super::super::package::Expressions as PackageExpressions;
use super::super::producer::Producers;
use super::super::values::BaselineRoots;
use super::package_preparation::prepare_package;
use super::source_factory::{
    before, complete, context_unavailable, run_stored_over, FactoryInputs, Production,
};
use super::{
    field_setup_slot, point_fault, prepare_package_points, prepare_wire_points, visit_program_rows,
    LoadBufferingDiagnostics, PreparedDataRoots, PreparedFieldProducts,
};
use crate::simulation::protocol::{MemoryModel, ProtocolSystem};

impl<'owner> LoadBufferingDiagnostics<'owner> {
    /// Consume only the ORIGINAL successfully constructed strict-package
    /// system. Its authentic first state/O, package/world, prepared reader
    /// products, native P custody and role universes enter the real H driver.
    /// The callback prepares Where only; it never executes H or an evaluator.
    #[allow(
        clippy::result_large_err,
        reason = "Move the original stop/completion and validated prefix without allocation after denial"
    )]
    #[implements("FR-226-AC-13")]
    pub(super) fn run_package_system<Where, M: MemoryModel>(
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
        self.run_package_system_using(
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

    /// Prepare the original consuming output token only after genuine cached
    /// native errors and setup have been checked, and before H frontier work.
    /// The callback is the owning result format's storage entry, never H or VM
    /// execution. Empty endpoint/OVER controls never invoke it.
    #[allow(
        clippy::result_large_err,
        reason = "Move original completion and output token after a stop without allocating"
    )]
    #[implements("FR-226-AC-13", "FR-226-AC-15")]
    pub(super) fn run_package_system_with_output<Where, M: MemoryModel, Output>(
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
        let result = self.run_package_system_using(
            system,
            identity,
            session,
            project,
            (prepare, &mut output),
        );
        (result, output)
    }

    #[allow(
        clippy::result_large_err,
        reason = "The original production preserves native stopped records by move"
    )]
    #[implements("FR-226-AC-13")]
    fn run_package_system_using<Where, M: MemoryModel, Output>(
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
        if system.protocol.is_some() || system.package_program.is_none() {
            return Err(before(point_fault(
                "the-package-factory-receives-its-original-package-system",
            )));
        }
        if !entry::has_endpoints(&system.program) || system.over_values.len() == 0 {
            return Ok((complete(), None));
        }
        if matches!(system.model.prepared_precheck_state(), Some(None)) {
            return Ok((context_unavailable(), None));
        }
        let mut producers = self.producers.borrow_mut();
        if matches!(system.model.prepared_precheck_context(), Some(Err(_))) {
            return match native::prepare_precheck_observation(
                &mut system.model,
                &mut producers,
                session,
            ) {
                Err(original) => Err(before(original)),
                Ok(()) => Err(before(point_fault(
                    "the-original-failed-o-cache-is-moved-by-its-native-owner",
                ))),
            };
        }
        let (model, field_products) = self
            .prepare_native_factory_model(system.model, &mut producers, session)
            .map_err(before)?;
        system.model = model;
        self.run_package_inputs_using(
            FactoryInputs::system(&system),
            &field_products,
            &mut producers,
            identity,
            session,
            project,
            output,
            |data, universes, producers| data.universes(universes, producers),
        )
    }
    /// Execute the same actual factory core while its constructor owner stays
    /// alive in the caller. The view only borrows already-produced inputs.
    #[allow(
        clippy::result_large_err,
        clippy::too_many_arguments,
        reason = "Lend original owner products without allocating a new execution carrier"
    )]
    #[implements("FR-226-AC-13")]
    pub(super) fn run_package_inputs_using<Where, Output>(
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
        output: (
            &mut impl FnMut(&DiagnosticBudget) -> Result<Output, fsl_foundation::budget::BudgetStop>,
            &mut Option<Output>,
        ),
        prepare_universe_roots: impl for<'data> FnOnce(
            &mut PreparedDataRoots<'data, 'owner>,
            &'data [Vec<filament_exact::ObjectReference>],
            &mut Producers<'owner>,
        ) -> Result<(), native::Stop>,
    ) -> Production<Where> {
        let (observed, observation) = match system.model.prepared_precheck_context() {
            Some(Ok(Some(context))) => context,
            Some(Ok(None)) => return Ok((context_unavailable(), None)),
            None | Some(Err(_)) => {
                return Err(before(point_fault(
                    "the-original-context-owner-publishes-success-or-moves-its-error",
                )))
            }
        };
        let package_program = system.package_program.ok_or_else(|| {
            before(point_fault(
                "the-original-package-program-remains-with-its-system",
            ))
        })?;
        let prepared = prepare_package(
            system.model,
            (observed, observation),
            system.program,
            package_program,
            self.owner,
            producers,
            session,
        )
        .map_err(|original| (original, None, None))?;
        let points = prepare_package_points(
            (system.model, observed, observation),
            (&prepared.slots, &prepared.clauses),
            self.owner,
            producers,
            session,
        )
        .map_err(before)?;
        let mut wire = prepare_wire_points(&points, self.owner, project)
            .map_err(|original| (original, None, None))?;
        let mut data = PreparedDataRoots::new(self.owner, producers).map_err(before)?;
        data.program(system.program, producers).map_err(before)?;
        prepare_universe_roots(&mut data, system.universes, producers).map_err(before)?;
        visit_program_rows::<_, _, native::Stop>(
            self.owner,
            || prepared.slots.iter(),
            &mut |slot| data.prepared_slot(slot, producers),
        )
        .map_err(before)?;
        visit_program_rows::<_, _, native::Stop>(
            self.owner,
            || prepared.clauses.iter(),
            &mut |clause| data.prepared_clause(clause, producers),
        )
        .map_err(before)?;
        data.prepared_equalities(&prepared.equality_inputs)
            .map_err(before)?;
        let facts = match system.model.prepared_precheck_observation_facts() {
            Some(Ok(facts)) => facts,
            None | Some(Err(_)) => {
                return Err(before(point_fault(
                    "the-original-successful-o-retains-its-actual-facts-product",
                )))
            }
        };
        data.observation_facts(facts, producers).map_err(before)?;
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
        let mut states = Vec::new();
        field_setup_slot(self.owner, &mut states)
            .map_err(|original| before(native::Stop::Projection(original)))?;
        states.push(observed.state());
        // Only the original admitted population/node pairing can justify this
        // selected reference. Cached O intentionally need not have provenance.
        // In particular, never fall back to a source-definition identity mint.
        super::super::driver::work(self.owner, 1)
            .map_err(|original| before(native::Stop::Projection(original)))?;
        let declaration = system
            .selected_diagnostic_over()
            .map_err(|original| before(native::Stop::Invariant(original)))?
            .map(|(declaration, _original_reference)| declaration);
        let population = match (declaration, observed.origin_custody()) {
            (Some(declaration), Some((indices, _))) => indices
                .population_node_with_work(declaration, &mut |units| {
                    self.owner
                        .charge(
                            filament_exact::Charge::new(filament_exact::ChargePoint::GraphEdge)
                                .work(filament_exact::Integer::from(units)),
                        )
                        .map_err(|original| {
                            native::Stop::Projection(ProjectionStop::Owned(original))
                        })
                })
                .map_err(before)?,
            _ => None,
        };
        if declaration.is_some() && population.is_none() {
            return Ok((context_unavailable(), None));
        }
        let output_slot = self.prepare_report_point_slot().map_err(before)?;
        let completion = {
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
                        Ok::<_, native::Stop>(())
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
                    Ok::<_, native::Stop>(())
                },
            )
            .map_err(before)?;
            visit_program_rows::<_, _, native::Stop>(
                self.owner,
                || data.copied_nodes.iter(),
                &mut |node: &filament_exact::NodeKey| {
                    field_setup_slot(self.owner, &mut nodes)?;
                    nodes.push(node);
                    Ok::<_, native::Stop>(())
                },
            )
            .map_err(before)?;
            if let Some(population) = population {
                field_setup_slot(self.owner, &mut nodes)
                    .map_err(|original| before(native::Stop::Projection(original)))?;
                nodes.push(population);
            }
            let baseline = BaselineRoots {
                enum_members: &data.enum_members,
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
                protocol: None,
                expressions: Expressions::Package(PackageExpressions {
                    model: system.model,
                    observed,
                    observation,
                    prepared: &prepared.slots,
                    operation_clauses: &prepared.clauses,
                    binder_keys: &system.program.package_binder_keys,
                    controls: &package_program.controls,
                    finish: package_program.finish.as_ref(),
                    session,
                    identity,
                    owner: self.owner,
                }),
                owner: self.owner,
                points: &points,
                identity,
                baseline: &baseline,
            };
            *output.1 = Some((output.0)(self.owner).map_err(|original| {
                before(native::Stop::Projection(ProjectionStop::Owned(original)))
            })?);
            run_stored_over(&native, system.over_values, population, producers)
        };
        self.finish_native_production(completion, &mut wire, output_slot)
    }
}
