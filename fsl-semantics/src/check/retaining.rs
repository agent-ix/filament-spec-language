// SPDX-License-Identifier: AGPL-3.0-or-later
//! Stage functions of `PackageDeclarations::check_retaining_protocols`, split at
//! the function's own stage comments (QSL-4184).

use super::*;

mod cx;
use crate::check::timed_model::TimedDrafts;
pub(super) use cx::{Cx, Late};
use filament_exact::{Meter, ScalarLimits};

/// Take the named fields out of the carried state as locals.
macro_rules! checkout {
    ($cx:ident; $($n:ident),* $(,)?) => {
        $(
            #[allow(unused_mut)]
            let mut $n = $cx.$n.take();
        )*
    };
}

/// Put the named locals back into the carried state for the later stages.
macro_rules! checkin {
    ($cx:ident; $($n:ident),* $(,)?) => {
        $($cx.$n = Late::new($n);)*
    };
}

impl PackageDeclarations {
    /// The timed facet gate (FR-230): refuses incomplete timed declarations and
    /// records each admitted `time` source on `self.time_sources`.
    pub(super) fn admit_timed_declarations(
        &mut self,
        limits: &CheckingLimits,
    ) -> Result<(), Vec<SemanticCheckRefusal>> {
        // FR-230: S2 retains every timed declaration independent of header
        // selection. S3 owns the facet gate and keeps incomplete timed
        // constructs from silently entering the checked package.
        if !self.timed_forms.is_empty() {
            let required = crate::value::layer::HeaderLayer::TemporalComplete;
            let selected = self.header_layers.clone();
            let admitted = crate::value::layer::HeaderLayer::closure(&selected).contains(&required);
            let units = time_units::TimeUnits::new(
                &self.units,
                &self.nominal_spans,
                &self.models,
                &self.dimension_equivalences,
                &self.source,
                &self.package_name,
            )
            .owned_by(&self.source_owners, &self.package_name);
            // The model a `time invariant` or `urgent` declaration belongs
            // to (FR-230 "Timed facet gate"): the one model the unit's
            // `time` members name, else the unit's one selected model.
            let timed_model: Option<&str> = {
                let named: std::collections::BTreeSet<&str> = self
                    .timed_forms
                    .iter()
                    .filter_map(|form| match form {
                        TimedDeclaration::TimeSource { form, .. } => Some(form.model.name.as_str()),
                        TimedDeclaration::TimeInvariant(_)
                        | TimedDeclaration::Urgent(_)
                        | TimedDeclaration::ClockType(_) => None,
                    })
                    .collect();
                match (named.len(), self.models.as_slice()) {
                    (1, _) => named.into_iter().next(),
                    (0, [model]) => model.alias(),
                    _ => None,
                }
            };
            let mut seen_time_sources = BTreeMap::new();
            let refusals = self
                .timed_forms
                .iter()
                .filter_map(|form| {
                    if admitted {
                        if let TimedDeclaration::TimeSource {
                            form: source,
                            owner,
                        } = form
                        {
                            // FR-480 "Selections and imports": the model the
                            // time source's own unit binds its alias to.
                            let alias = source.model.name.as_str();
                            let timed = self
                                .model_spellings
                                .model(&self.models, self.source_owners.get(owner), alias)
                                .or_else(|| {
                                    self.models.iter().find(|model| {
                                        model.visible_in(self.source_owners.get(owner))
                                            && model.source_object_time_node(alias).is_some()
                                    })
                                });
                            // FR-230: at most one `time` member per state model, so
                            // two aliases of one package are one key; an alias
                            // that did not resolve keys by its spelling.
                            let identity = timed.map(|model| &model.selection().identity);
                            let key = (identity, if identity.is_some() { "" } else { alias });
                            if let Some(&first) = seen_time_sources.get(&key) {
                                return Some(SemanticCheckRefusal {
                                    location: root(Origin::Expression),
                                    cause: Box::new(CheckCause::Temporal(Edge::new(
                                        TemporalCause::DuplicateTimeSource {
                                            model: source.model.name.clone(),
                                            first,
                                            span: source.span,
                                        },
                                    ))),
                                });
                            }
                            seen_time_sources.insert(key, source.span);
                            if let Some(model) = timed {
                                let model_nodes = model.source_object_time_node(alias).map_or_else(
                                    || model.object_type_model_node_keys(),
                                    |node| vec![node],
                                );
                                let [model_node] = model_nodes.as_slice() else {
                                    let cause = if model_nodes.is_empty() {
                                        TemporalCause::MissingTimedModel {
                                            name: source.model.name.clone(),
                                            span: source.model.span,
                                        }
                                    } else {
                                        TemporalCause::AmbiguousTimedModel {
                                            name: source.model.name.clone(),
                                            span: source.model.span,
                                        }
                                    };
                                    return Some(SemanticCheckRefusal {
                                        location: root(Origin::Expression),
                                        cause: Box::new(CheckCause::Temporal(Edge::new(cause))),
                                    });
                                };
                                let target = match units.target(&source.unit.name) {
                                    Ok(Some(target)) => target,
                                    Ok(None) => {
                                        return Some(SemanticCheckRefusal {
                                            location: root(Origin::Expression),
                                            cause: Box::new(CheckCause::Temporal(Edge::new(
                                                TemporalCause::MalformedTimeUnit {
                                                    name: source.unit.name.clone(),
                                                    span: source.unit.span,
                                                },
                                            ))),
                                        });
                                    }
                                    Err(cause) => {
                                        return Some(SemanticCheckRefusal {
                                            location: root(Origin::Expression),
                                            cause: Box::new(CheckCause::Temporal(Edge::new(
                                                TemporalCause::TimeQuantity {
                                                    cause: Box::new(cause),
                                                    span: source.unit.span,
                                                },
                                            ))),
                                        });
                                    }
                                };
                                let mut tick_operation_key = None;
                                let mut tick_operation_span = None;
                                let source_kind = match &source.source {
                                    fsl_forms::TimeSourceSyntax::Dense => TimeSourceKind::Dense,
                                    fsl_forms::TimeSourceSyntax::Tick { operation, period } => {
                                        let operations = model.tick_operation_keys(operation);
                                        let [resolved] = operations.as_slice() else {
                                            let cause = if operations.is_empty() {
                                                TemporalCause::MissingTickOperation {
                                                    name: operation.name.clone(),
                                                    span: operation.span,
                                                }
                                            } else {
                                                TemporalCause::AmbiguousTickOperation {
                                                    name: operation.name.clone(),
                                                    span: operation.span,
                                                }
                                            };
                                            return Some(SemanticCheckRefusal {
                                                location: root(Origin::Expression),
                                                cause: Box::new(CheckCause::Temporal(Edge::new(
                                                    cause,
                                                ))),
                                            });
                                        };
                                        tick_operation_key = Some((*resolved).clone());
                                        tick_operation_span = Some(operation.span);
                                        let magnitude = match probabilistic::exact_value(
                                            &period.magnitude,
                                            limits.rational_bits(),
                                        ) {
                                            Ok(value) => value,
                                            Err(probabilistic::ExactFault::ZeroDenominator) => {
                                                return Some(SemanticCheckRefusal {
                                                    location: root(Origin::Expression),
                                                    cause: Box::new(CheckCause::Temporal(
                                                        Edge::new(TemporalCause::ZeroDenominator {
                                                            span: period.magnitude.span,
                                                        }),
                                                    )),
                                                });
                                            }
                                            Err(probabilistic::ExactFault::AboveCeiling {
                                                bits,
                                            }) => {
                                                return Some(SemanticCheckRefusal {
                                                    location: root(Origin::Expression),
                                                    cause: Box::new(CheckCause::ResourceExhausted(
                                                        Box::new(StageLimitCause {
                                                            stage: CheckingStage::Typing,
                                                            kind: CheckingLimitKind::RationalBits,
                                                            limit: limits.rational_bits(),
                                                            actual: u128::from(bits),
                                                            region: region::region(
                                                                &self.source,
                                                                self.embedding.as_deref(),
                                                                period.magnitude.span,
                                                            ),
                                                        }),
                                                    )),
                                                });
                                            }
                                        };
                                        let converted = match units.convert(
                                            &magnitude,
                                            &period.unit.name,
                                            &target,
                                        ) {
                                            Ok(value) => value,
                                            Err(cause) => {
                                                // A period of another time
                                                // dimension refuses at the
                                                // period; one that is no time
                                                // unit, at the unit.
                                                let span = if matches!(
                                                    cause,
                                                    TimeUnitCause::OtherTimeDimension { .. }
                                                ) {
                                                    period.span
                                                } else {
                                                    period.unit.span
                                                };
                                                return Some(SemanticCheckRefusal {
                                                    location: root(Origin::Expression),
                                                    cause: Box::new(CheckCause::Temporal(
                                                        Edge::new(TemporalCause::TimeQuantity {
                                                            cause: Box::new(cause),
                                                            span,
                                                        }),
                                                    )),
                                                });
                                            }
                                        };
                                        if converted.is_zero()
                                            || converted.numerator().is_negative()
                                        {
                                            return Some(SemanticCheckRefusal {
                                                location: root(Origin::Expression),
                                                cause: Box::new(CheckCause::Temporal(Edge::new(
                                                    TemporalCause::InvalidTickPeriod {
                                                        span: period.span,
                                                    },
                                                ))),
                                            });
                                        }
                                        TimeSourceKind::Tick {
                                            operation: resolved.node.clone(),
                                            period: converted,
                                        }
                                    }
                                };
                                self.time_sources.push(ModelTimeSource {
                                    model: source.model.name.clone(),
                                    span: source.span,
                                    declared_in: self.source_owners.get(owner).cloned(),
                                    model_node: model_node.clone(),
                                    tick_operation_key,
                                    tick_operation_span,
                                    tick_operation_anchor: None,
                                    source: source_kind,
                                    unit: source.unit.name.clone(),
                                    unit_node: target.unit(),
                                    time_dimension: target.dimension(),
                                    nominal_nodes: target.nominal_nodes().to_vec(),
                                });
                                return None;
                            }
                            return Some(SemanticCheckRefusal {
                                location: root(Origin::Expression),
                                cause: Box::new(CheckCause::Temporal(Edge::new(
                                    TemporalCause::MissingTimedModel {
                                        name: source.model.name.clone(),
                                        span: source.model.span,
                                    },
                                ))),
                            });
                        }
                        // FR-230 "Clock-typed positions": a `Clock` in a
                        // declared type position is admitted (the assembler
                        // kept its declaration out of the value world); one
                        // inside an expression has no checked form.
                        if let TimedDeclaration::ClockType(position) = form {
                            return match position.site {
                                ClockSite::Declaration => None,
                                // FR-230 "Records, tuples and unions": a
                                // clock-bearing value read whole, or a
                                // literal with a clock component outside a
                                // reset.
                                ClockSite::Expression(used) => Some(SemanticCheckRefusal {
                                    location: root(Origin::Expression),
                                    cause: Box::new(CheckCause::Temporal(Edge::new(match used {
                                        ClockUse::Literal => TemporalCause::ClockWrite {
                                            span: position.span,
                                        },
                                        ClockUse::Conversion
                                        | ClockUse::Instances
                                        | ClockUse::Accumulation => {
                                            TemporalCause::ClockReadOutsideConstraint {
                                                span: position.span,
                                            }
                                        }
                                    }))),
                                }),
                            };
                        }
                        // A time invariant and an `urgent` declaration are
                        // checked with the clauses they read (`timed_model`).
                        return None;
                    }
                    let cause =
                        CheckCause::Temporal(Edge::new(TemporalCause::TimedFacetRequired {
                            construct: form.construct(),
                            owner: form.owner(timed_model).to_owned(),
                            selected: selected.clone(),
                            required,
                            span: form.span(),
                        }));
                    Some(SemanticCheckRefusal {
                        location: root(Origin::Expression),
                        cause: Box::new(cause),
                    })
                })
                .collect::<Vec<_>>();
            if !refusals.is_empty() {
                return Err(refusals);
            }
        }
        Ok(())
    }

    /// The checking stage's work meter and the timed reader's drafts, read
    /// before the state clauses are typed (FR-230).
    pub(super) fn timed_prelude(
        &mut self,
        limits: &CheckingLimits,
        cancel: &Cancel,
    ) -> Result<(ScalarLimits, Meter, TimedDrafts, DeclarationRegions), Vec<SemanticCheckRefusal>>
    {
        // The checking stage's work meter, created before the timed reader so
        // its unfoldings and every later charge draw on the one budget.
        let contract_meter_limits = filament_exact::ScalarLimits {
            work_units: limits.work_budget(),
            integer_bits: limits.rational_bits(),
            ..family::SCALAR_LIMITS_UNLIMITED
        };
        let mut contract_meter =
            filament_exact::Meter::new(contract_meter_limits).with_cancel(cancel.clone());
        // FR-230: the clocks of each timed model, read out of the state
        // clauses before they are typed.
        let timed_drafts = {
            let units = time_units::TimeUnits::new(
                &self.units,
                &self.nominal_spans,
                &self.models,
                &self.dimension_equivalences,
                &self.source,
                &self.package_name,
            )
            .owned_by(&self.source_owners, &self.package_name);
            timed_model::prepare(
                &timed_model::Inputs {
                    models: &self.models,
                    types: &self.types,
                    time_sources: &self.time_sources,
                    timed_forms: &self.timed_forms,
                    source_owners: &self.source_owners,
                    spellings: &self.model_spellings,
                    clock_reading: &self.clock_reading,
                    operation_bodies: &self.operation_bodies,
                    units: &units,
                    rational_bits: limits.rational_bits(),
                    nodes: limits.nodes(),
                    model_spans: &self.declared_type_spans,
                    locate: &|span| region::region(&self.source, self.embedding.as_deref(), span),
                },
                &mut self.state_clauses,
                &mut contract_meter,
            )
            .map_err(|refusal| vec![refusal])?
        };
        // FR-096: a family limit's locus resolves through the unit's spans.
        let regions = self.regions();
        Ok((contract_meter_limits, contract_meter, timed_drafts, regions))
    }
}

pub(super) fn stage_names_and_task_sets(cx: &mut Cx<'_>) -> Result<(), Vec<SemanticCheckRefusal>> {
    checkout!(cx; limits,self_dimension_equivalences,self_embedding,self_execution_point_keys,self_functions,self_header_layers,self_models,self_nominal_spans,self_package_name,self_source,self_state_clauses,self_task_set_forms,self_units);
    let mut refusals = Vec::new();
    let mut unit_refusals = Vec::new();
    // FSL FR-246: the task sets and the claims over them. They are timed
    // forms, so FR-230's facet gate admits them; every defect is reported.
    let mut checked_task_sets = CheckedTaskSets::default();
    let mut task_sets_admitted = false;
    if !self_task_set_forms.is_empty() {
        let required = crate::value::layer::HeaderLayer::TemporalComplete;
        let selected = self_header_layers.clone();
        let admitted = crate::value::layer::HeaderLayer::closure(&selected).contains(&required);
        task_sets_admitted = admitted;
        if admitted {
            let units = time_units::TimeUnits::new(
                &self_units,
                &self_nominal_spans,
                &self_models,
                &self_dimension_equivalences,
                &self_source,
                &self_package_name,
            );
            let checked = task_set::check(
                &self_task_set_forms,
                &units,
                limits.rational_bits(),
                &self_package_name,
            );
            for finding in checked.findings {
                refusals.push(SemanticCheckRefusal {
                    location: root(Origin::Expression),
                    cause: Box::new(match finding {
                        task_set::Finding::Cause(cause) => CheckCause::Temporal(Edge::new(cause)),
                        task_set::Finding::RationalBits { span, bits } => {
                            CheckCause::ResourceExhausted(Box::new(StageLimitCause {
                                stage: CheckingStage::Typing,
                                kind: CheckingLimitKind::RationalBits,
                                limit: limits.rational_bits(),
                                actual: u128::from(bits),
                                region: region::region(
                                    &self_source,
                                    self_embedding.as_deref(),
                                    span,
                                ),
                            }))
                        }
                    }),
                });
            }
            checked_task_sets = checked.model;
        } else {
            refusals.extend(self_task_set_forms.iter().map(|form| SemanticCheckRefusal {
                location: root(Origin::Expression),
                cause: Box::new(CheckCause::Temporal(Edge::new(
                    TemporalCause::TimedFacetRequired {
                        construct: form.construct(),
                        owner: form.owner(),
                        selected: selected.clone(),
                        required,
                        span: form.span(),
                    },
                ))),
            }));
        }
    }
    // One pass groups every declaration by name, so the
    // duplicate check is a map lookup per declaration, not a pairwise
    // comparison. Each group's declarations stay in declaration order,
    // functions first. FR-104/FR-109: state clauses and functions share
    // one selection namespace, so a clause named like another clause or
    // a function refuses at every declaration of the name.
    let mut by_name: BTreeMap<&str, Vec<Location>> = BTreeMap::new();
    for (index, function) in self_functions.iter().enumerate() {
        by_name
            .entry(function.name.as_str())
            .or_default()
            .push(body_location(index, &function.name));
    }
    for (index, clause) in self_state_clauses.iter().enumerate() {
        by_name
            .entry(clause.name.as_str())
            .or_default()
            .push(clause_location(index, &clause.name));
    }
    let declarations = self_functions
        .iter()
        .enumerate()
        .map(|(index, function)| (function.name.as_str(), body_location(index, &function.name)))
        .chain(
            self_state_clauses
                .iter()
                .enumerate()
                .map(|(index, clause)| {
                    (clause.name.as_str(), clause_location(index, &clause.name))
                }),
        );
    for (name, location) in declarations {
        let loci = by_name.get(name).map_or(&[][..], Vec::as_slice);
        if loci.len() > 1 {
            refusals.push(SemanticCheckRefusal {
                location,
                cause: Box::new(CheckCause::AmbiguousName {
                    name: name.to_owned(),
                    loci: loci.to_vec(),
                }),
            });
        }
    }
    // FR-488: a function parameter in the reserved slot form is refused
    // at the parameter's own identifier.
    for (index, function) in self_functions.iter().enumerate() {
        let spans = function.parameter_spans();
        for (position, (name, _)) in function.parameters.iter().enumerate() {
            let identifier = spans
                .and_then(|spans| spans.get(position))
                .and_then(|span| {
                    Some(fsl_foundation::Span {
                        start: span.start,
                        end: span.start.checked_add(name.len())?,
                    })
                });
            refusals.extend(reserved_slot_refusal(
                name,
                identifier,
                &body_location(index, &function.name),
            ));
        }
    }
    if !refusals.is_empty() {
        return Err(refusals);
    }
    if let Some(name) = self_execution_point_keys.iter().find(|name| {
        !self_state_clauses
            .iter()
            .any(|clause| &clause.name == *name)
    }) {
        return Err(vec![SemanticCheckRefusal {
            location: root(Origin::Expression),
            cause: Box::new(CheckCause::MissingName(name.clone())),
        }]);
    }
    checkin!(cx; limits,self_dimension_equivalences,self_embedding,self_functions,self_header_layers,self_models,self_nominal_spans,self_package_name,self_source,self_state_clauses,self_task_set_forms,self_units,checked_task_sets,refusals,task_sets_admitted,unit_refusals);
    Ok(())
}

pub(super) fn stage_scope(cx: &mut Cx<'_>) -> Result<(), Vec<SemanticCheckRefusal>> {
    checkout!(cx; self_aliases,self_clock_reading,self_decimal_literal_limits,self_dispatch_operations,self_enums,self_function_selections,self_functions,self_header_layers,self_hybrid_claims,self_hybrids,self_hyper_clauses,self_ieee_profile,self_imports,self_integer_division,self_model_clauses,self_model_operations,self_model_records,self_model_spellings,self_model_type_aliases,self_models,self_operation_clauses,self_operations,self_package_name,self_probabilistic,self_protocols,self_refinements,self_relationships,self_source,self_source_owners,self_state_clauses,self_state_graph_claims,self_temporal_clauses,self_terminals,self_time_sources,self_type_invariants,self_types,self_unit_alias_names,self_units,self_untyped_members,self_variant_types);
    // Every declared signature is resolved against the package `Scope`
    // before dispatch validation, which compares resolved types.
    let complete_value = self_function_selections
        .values()
        .any(state_clause::is_complete_value)
        || self_state_clauses
            .iter()
            .any(|clause| state_clause::is_complete_value(&clause.selection));
    // Model intake currently admits only `filament.model.complete/v1`.
    // Carry that selection into S3 so the inherited-edge rule is
    // confined to a package with an admitted model.
    let complete_model = !self_models.is_empty();
    let package_unit_ids = self_model_spellings.package_unit_ids();
    let scope = Scope::new(
        self_types,
        self_operations,
        self_enums,
        self_aliases,
        self_model_operations,
        self_ieee_profile,
        self_dispatch_operations,
    )
    .with_variant_types(self_variant_types)
    .with_untyped_members(self_untyped_members)
    .with_model_spellings(self_model_spellings)
    .with_source_owners(self_source_owners.clone())
    .with_primary_source(self_source.clone())
    .with_type_argument_aliases(
        self_unit_alias_names.clone(),
        self_model_type_aliases.clone(),
    )
    .with_model_records(self_model_records)
    .with_unit_bounds(&self_models)
    .with_relationships(self_relationships)
    .with_imports(self_imports)
    .with_integer_division(self_integer_division)
    .with_complete_value(complete_value)
    .with_decimal_literal_limits(self_decimal_literal_limits)
    .with_known_populations(refinement::population_names(&self_models))
    .with_clock_places(&self_models)
    .with_clock_place_keys(&self_models, &self_time_sources, &self_package_name)
    .with_clock_reading(
        self_clock_reading
            .iter()
            .map(|declaration| declaration.function.name.clone())
            .collect(),
    )
    .with_history_names(refinement::history_names(&self_refinements))
    .with_complete_model(complete_model)
    .with_model_ports(
        self_models
            .iter()
            .flat_map(AdmittedModel::port_roles)
            .collect(),
    )
    .with_declared_units(&self_units)
    .with_protocols(
        self_protocols
            .iter()
            .map(|protocol| protocol.name.name.as_str()),
    );
    let model_selected = crate::value::layer::HeaderLayer::closure(&self_header_layers)
        .contains(&crate::value::layer::HeaderLayer::ModelComplete);
    let mut model_context_calls = Vec::new();
    if model_selected {
        for clause in &self_state_clauses {
            model_context_calls.extend(layer::called_functions(&clause.body));
        }
        for clause in &self_operation_clauses {
            model_context_calls.extend(layer::called_functions(&clause.clause.expression));
        }
        for temporal in &self_temporal_clauses {
            add_temporal_model_calls(&temporal.form, &mut model_context_calls);
        }
        for claim in &self_state_graph_claims {
            let mut include_predicate = |predicate: &fsl_forms::StateGraphPredicateForm| {
                for operand in &predicate.operands {
                    model_context_calls.extend(layer::called_functions(&operand.expression));
                }
                for scope in &predicate.scopes {
                    for (_, value) in scope {
                        model_context_calls.extend(layer::called_functions(&value.expression));
                    }
                }
            };
            match &claim.form.kind {
                fsl_forms::StateGraphClaimKind::Possible { target } => {
                    include_predicate(target);
                }
                fsl_forms::StateGraphClaimKind::AlwaysPossible { from, target } => {
                    if let Some(from) = from {
                        include_predicate(from);
                    }
                    include_predicate(target);
                }
                fsl_forms::StateGraphClaimKind::UniquePath { from, to } => {
                    include_predicate(from);
                    include_predicate(to);
                }
            }
        }
        for invariant in &self_type_invariants {
            model_context_calls.extend(layer::called_functions(&invariant.invariant.expression));
        }
        for terminal in &self_terminals {
            if let terminal::TerminalClauseKind::When { predicate, .. } = &terminal.kind {
                model_context_calls.extend(layer::called_functions(&predicate.expression));
            }
        }
        for claim in &self_hybrid_claims {
            add_temporal_model_calls(&claim.form, &mut model_context_calls);
        }
        for hybrid in &self_hybrids {
            if let Some(initial) = &hybrid.form.initial {
                for entry in &initial.entries {
                    model_context_calls
                        .extend(layer::called_functions(&entry.condition.expression));
                }
            }
            for mode in &hybrid.form.modes {
                model_context_calls.extend(layer::called_functions(&mode.invariant.expression));
                for equation in &mode.equations {
                    model_context_calls.extend(layer::called_functions(&equation.rate.expression));
                }
                for transition in &mode.transitions {
                    model_context_calls
                        .extend(layer::called_functions(&transition.guard.expression));
                    model_context_calls
                        .extend(layer::called_functions(&transition.reset.expression));
                }
            }
        }
        for declaration in &self_probabilistic {
            match declaration {
                ProbabilisticDeclaration::Random(random) => {
                    for value in &random.support {
                        model_context_calls
                            .extend(layer::called_functions(&value.value.expression));
                    }
                }
                ProbabilisticDeclaration::Reward(reward) => {
                    model_context_calls
                        .extend(layer::called_functions(&reward.expression.expression));
                }
                ProbabilisticDeclaration::Claim(claim) => {
                    add_activation_model_calls(&claim.activation, &mut model_context_calls);
                    add_probabilistic_body_model_calls(&claim.body, &mut model_context_calls);
                }
                ProbabilisticDeclaration::Delay(_) | ProbabilisticDeclaration::Workload(_) => {}
            }
        }
        for hyper in &self_hyper_clauses {
            match hyper {
                HyperDeclaration::Behaviours(form) => {
                    if let Some(matched) = &form.match_block {
                        model_context_calls.extend(layer::called_functions(&matched.expression));
                    }
                    add_temporal_formula_model_calls(&form.body, &mut model_context_calls);
                }
                HyperDeclaration::Finite(form) => {
                    model_context_calls.extend(layer::called_functions(&form.body.expression));
                }
                HyperDeclaration::Relation(form) => {
                    model_context_calls.extend(layer::called_functions(&form.body.expression));
                }
            }
        }
        for refinement in &self_refinements {
            for row in &refinement.form.rows {
                match row {
                    fsl_forms::RefinementRowForm::Object(row) => {
                        for field in &row.fields {
                            model_context_calls
                                .extend(layer::called_functions(&field.value.expression));
                        }
                    }
                    fsl_forms::RefinementRowForm::History(row) => {
                        for update in &row.updates {
                            model_context_calls
                                .extend(layer::called_functions(&update.value.expression));
                        }
                    }
                    fsl_forms::RefinementRowForm::Population(_)
                    | fsl_forms::RefinementRowForm::Step(_)
                    | fsl_forms::RefinementRowForm::Fairness(_) => {}
                }
            }
        }
    }
    let function_indices: std::collections::BTreeMap<_, _> = self_functions
        .iter()
        .enumerate()
        .map(|(index, function)| (function.name.as_str(), index))
        .collect();
    let mut model_function_bodies = vec![false; self_functions.len()];
    // Operation bodies and their synthesized precondition functions are
    // model-family declarations even when no ordinary named function
    // calls them. They can read model populations just like clauses
    // reached from a model-context function.
    for index in self_model_clauses.keys() {
        if let Some(model_function) = model_function_bodies.get_mut(*index) {
            *model_function = true;
        }
    }
    while let Some(name) = model_context_calls.pop() {
        let Some(index) = function_indices.get(name.as_str()).copied() else {
            continue;
        };
        if model_function_bodies[index] {
            continue;
        }
        model_function_bodies[index] = true;
        model_context_calls.extend(layer::called_functions(&self_functions[index].body));
    }
    checkin!(cx; self_clock_reading,self_function_selections,self_functions,self_header_layers,self_hybrid_claims,self_hybrids,self_hyper_clauses,self_model_clauses,self_models,self_operation_clauses,self_package_name,self_probabilistic,self_protocols,self_refinements,self_source,self_source_owners,self_state_clauses,self_state_graph_claims,self_temporal_clauses,self_terminals,self_time_sources,self_type_invariants,self_unit_alias_names,self_units,complete_value,model_function_bodies,package_unit_ids,scope);
    Ok(())
}
