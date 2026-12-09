// SPDX-License-Identifier: AGPL-3.0-or-later
//! Stage functions of `PackageDeclarations::check_retaining_protocols`, split at
//! the function's own stage comments (QSL-4184).

use super::*;
use crate::check::node_walk::NodeWalk;
use filament_checked::model::temporal::{TemporalProfile, TimeSourceKind};

mod cx;
use crate::check::timed_model::TimedDrafts;
pub(super) use cx::{Cx, Late};
use filament_exact::{Meter, ScalarLimits};

/// Take the named fields out of the carried state as locals.
macro_rules! checkout {
    ($cx:ident; $($n:ident),* $(,)?) => {
        $(
            #[allow(unused_mut, reason = "a stage reads some checked-out fields and rebinds others")]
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
    let unit_refusals = Vec::new();
    // FSL FR-246: the task sets and the claims over them. They are timed
    // forms, so FR-230's facet gate admits them; every defect is reported.
    let mut checked_task_sets = task_set::TaskSetsDraft::default();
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
    checkin!(cx; self_clock_reading,self_function_selections,self_functions,self_header_layers,self_hybrid_claims,self_hybrids,self_hyper_clauses,self_model_clauses,self_models,self_operation_clauses,self_package_name,self_probabilistic,self_protocols,self_refinements,self_source,self_source_owners,self_state_clauses,self_state_graph_claims,self_temporal_clauses,self_terminals,self_time_sources,self_type_invariants,self_unit_alias_names,self_units,model_function_bodies,package_unit_ids,scope);
    Ok(())
}

pub(super) fn stage_signatures_and_models(
    cx: &mut Cx<'_>,
) -> Result<(), Vec<SemanticCheckRefusal>> {
    checkout!(cx; contract_meter,limits,refusals,scope,self_clause_declaration_spans,self_declared_site_spans,self_declared_type_spans,self_dimension_equivalences,self_dispatch_tables,self_embedding,self_functions,self_header_layers,self_held_extensions,self_hybrids,self_hyper_clauses,self_model_clauses,self_model_inputs,self_models,self_package_name,self_pending_types,self_probabilistic,self_profile_selections,self_protocol_profile,self_refinements,self_resolved_signatures,self_source,self_source_object_identity_fields,self_source_owners,self_state_clauses,self_synthesis_forms,self_synthesized_spans,self_temporal_clauses,self_time_sources);
    let symmetric_objects = self_models
        .iter()
        .flat_map(|model| model.symmetric_object_types(|sub, sup| scope.types().conforms(sub, sup)))
        .collect();
    let scope = scope.with_symmetric_objects(symmetric_objects);
    let dispatch_tables = self_dispatch_tables;
    if let Some(index) = self_resolved_signatures.first_out_of_range(self_functions.len()) {
        return Err(vec![invalid_dispatch(
            root(Origin::Expression),
            InvalidDispatchDeclaration::ResolvedSignatureOutOfRange { index },
        )]);
    }
    let mut signatures: Vec<Signature> = Vec::with_capacity(self_functions.len());
    for (index, function) in self_functions.iter().enumerate() {
        let location = body_location(index, &function.name);
        let resolved = match self_resolved_signatures.get(index) {
            // `check::checked_dispatch`'s synthesized clauses: already
            // resolved from a model signature, never rendered back into
            // syntax (see that module's own doc).
            Some((parameters, result)) => Ok((parameters.clone(), result.clone())),
            None => resolve_signature(&scope, function, &location),
        };
        match resolved {
            Ok((parameters, result)) => signatures.push(Signature {
                name: function.name.clone(),
                parameters,
                result,
                callable_by_name: function.callable_by_name(),
            }),
            Err(mut function_refusals) => refusals.append(&mut function_refusals),
        }
    }
    if !refusals.is_empty() {
        return Err(refusals);
    }
    let signature_bounds: BTreeMap<String, check::SignatureBounds> = self_functions
        .iter()
        .map(|function| {
            let bounds = check::SignatureBounds {
                parameters: function
                    .parameters
                    .iter()
                    .map(|(_, form)| scope.form_bounds(form))
                    .collect(),
                result: scope.form_bounds(&function.result),
            };
            (function.name.clone(), bounds)
        })
        .collect();
    let mut scope = scope.with_signature_bounds(signature_bounds);
    let has_ieee_literal = self_functions.iter().any(|function| {
        function.body.contains_ieee_literal()
            || function
                .measure
                .as_ref()
                .is_some_and(fsl_forms::Expression::contains_ieee_literal)
    }) || self_state_clauses
        .iter()
        .any(|clause| clause.body.contains_ieee_literal())
        || self_temporal_clauses
            .iter()
            .any(temporal_clause::TemporalDeclaration::has_ieee_literal)
        || self_hyper_clauses
            .iter()
            .any(hyper_clause::declaration_has_ieee_literal)
        || self_synthesis_forms.iter().any(|form| {
            form.objective
                .as_ref()
                .is_some_and(|objective| objective.expression.expression.contains_ieee_literal())
                || form.satisfies.expression.contains_ieee_literal()
        });
    scope
        .select_declared_ieee_profile(&signatures, has_ieee_literal)
        .map_err(|refusal| vec![refusal])?;
    let signatures = Signatures::new(signatures);
    let (checked_syntheses, synthesis_nodes) = synthesis::check_forms(
        &self_synthesis_forms,
        synthesis::SynthesisCheckContext {
            scope: &scope,
            signatures: &signatures,
            source: &self_source,
            source_owners: &self_source_owners,
            package_name: &self_package_name,
            profile_selections: &self_profile_selections,
            models: &self_models,
            hybrid_models: &self_hybrids
                .iter()
                .map(|declaration| declaration.form.name.name.clone())
                .collect(),
            probabilistic: &self_probabilistic,
            time_sources: &self_time_sources,
            hybrids: &self_hybrids,
            dispatch_tables: &dispatch_tables,
            sealing_meter: &mut contract_meter,
            limits,
        },
    )?;
    let mut seen_operations = std::collections::BTreeSet::new();
    for operation in &scope.dispatch_operations {
        if !seen_operations.insert((operation.receiver_type.clone(), operation.member.clone())) {
            refusals.push(invalid_dispatch(
                root(Origin::Expression),
                InvalidDispatchDeclaration::DuplicateOperation {
                    receiver_type: operation.receiver_type.clone(),
                    member: operation.member.clone(),
                },
            ));
        }
    }
    if !refusals.is_empty() {
        return Err(refusals);
    }
    for operation in &scope.dispatch_operations {
        let Some(table) = dispatch_tables.get(operation.table) else {
            refusals.push(invalid_dispatch(
                root(Origin::Expression),
                InvalidDispatchDeclaration::TableOutOfRange {
                    member: operation.member.clone(),
                    table: operation.table,
                },
            ));
            continue;
        };
        for (_, candidate) in table.entries() {
            if let Err(refusal) = validate_dispatch_function(
                signatures.as_slice(),
                candidate.body(),
                &operation.parameters,
                &operation.result,
                DispatchFunctionRole::Body,
            ) {
                refusals.push(refusal);
            }
            if let Some(precondition) = candidate.precondition() {
                if let Err(refusal) = validate_dispatch_function(
                    signatures.as_slice(),
                    precondition,
                    &operation.parameters,
                    &ValueType::Boolean,
                    DispatchFunctionRole::Precondition,
                ) {
                    refusals.push(refusal);
                }
            }
            for &clause in candidate.precondition_clauses() {
                if let Err(refusal) = validate_dispatch_function(
                    signatures.as_slice(),
                    clause,
                    &operation.parameters,
                    &ValueType::Boolean,
                    DispatchFunctionRole::PreconditionClause,
                ) {
                    refusals.push(refusal);
                }
            }
        }
    }
    if !refusals.is_empty() {
        return Err(refusals);
    }
    let source = self_source;
    let package_name = self_package_name;
    let mut type_spans = self_declared_type_spans;
    for (index, equivalence) in self_dimension_equivalences.iter().enumerate() {
        type_spans.insert(lowering::equivalence_origin(index), equivalence.span);
    }
    for refinement in &self_refinements {
        type_spans.insert(
            refinement_origin(&refinement.form.name.name),
            refinement.form.span,
        );
    }
    for (index, source) in self_time_sources.iter().enumerate() {
        type_spans.insert(time_source_origin(index), source.span);
        if let Some(span) = source.tick_operation_span {
            type_spans.insert(time_operation_origin(index), span);
        }
    }
    let site_spans = self_declared_site_spans;
    let synthesized_spans = self_synthesized_spans;
    let clause_declaration_spans = self_clause_declaration_spans;
    let embedding = self_embedding;
    let form_spans = self_functions
        .iter()
        .map(|function| function.spans().cloned())
        .collect();
    let function_parameter_spans: Vec<_> = self_functions
        .iter()
        .map(|function| function.parameter_spans().map(<[_]>::to_vec))
        .collect();
    let owner = node_key::SourceOwner::from(&source);
    let source_owners: BTreeMap<String, node_key::SourceOwner> = self_source_owners
        .iter()
        .map(|(name, source)| (name.clone(), node_key::SourceOwner::from(source)))
        .collect();
    let protocol_profile = self_protocol_profile;
    let header_layers = self_header_layers;
    let source_object_identity_fields = self_source_object_identity_fields;
    let source_packages: Vec<_> = self_models
        .iter()
        .filter_map(|model| model.source_package().cloned())
        .collect();
    let mut held_extensions: Vec<_> = self_held_extensions.iter().collect();
    held_extensions.sort_by(|a, b| {
        let (a, b) = (a.definition(), b.definition());
        (a.authority(), a.identity()).cmp(&(b.authority(), b.identity()))
    });
    let extension_selections: Vec<_> = held_extensions
        .iter()
        .map(|held| held.definition().clone())
        .collect();
    let extension_definitions: Vec<_> = held_extensions
        .iter()
        .map(|held| held.checked_definition().clone())
        .collect();
    let models = self_models;
    let operation_effects = checked_model_operation_effects(&models, &source);
    let model_inputs = self_model_inputs;
    let model_versions = model_inputs
        .as_ref()
        .map(|(_, versions, _)| versions.clone())
        .unwrap_or_default();
    let pending_types = self_pending_types.map(|staged| std::cell::RefCell::new(staged.0));
    let (model_objects, object_types) = model_object_tables(&models);
    let (model_owners, owner_types) = model_owner_tables(&models);
    let model_non_owners = model_non_owner_tables(&models);
    let model_names = abstraction::model_names(&models);
    // FSpec FR-490: the model alias of each temporal clause's subject, and
    // the unit's `predicate` declarations.
    let temporal_subject_aliases: BTreeMap<String, String> = self_temporal_clauses
        .iter()
        .filter_map(|clause| {
            Some((
                clause.form.name.name.clone(),
                FslCheckedGraph::subject_alias_of(&clause.form.over.value_type.head)?,
            ))
        })
        .collect();
    let predicate_names: std::collections::BTreeSet<String> = self_functions
        .iter()
        .filter(|function| function.kind() == fsl_forms::DeclarationKind::Predicate)
        .map(|function| function.name.clone())
        .collect();
    let model_populations = model_population_tables(&models);
    let population_bounds = checked_population_bounds(&models);
    let population_keys = population_key_table(&models);
    let protocol_population_types = models
        .iter()
        .flat_map(AdmittedModel::named_populations)
        .filter_map(|population| {
            let node = crate::model::key::population_node_key(population.key).ok()?;
            Some((node, (population.key.clone(), population.members)))
        })
        .collect();
    let declaration_keys = models
        .iter()
        .flat_map(AdmittedModel::record_keys)
        .cloned()
        .collect();
    let object_nodes = object_types
        .keys()
        .chain(owner_types.keys())
        .filter_map(|declaration| {
            models
                .iter()
                .find_map(|model| model.model_node_key(declaration))
                .map(|node| (declaration.clone(), node))
        })
        .collect();
    // FR-094 (ADR-013 O-01): a selection is the identity alone, so aliases
    // that admit one package share its selection; two different admitted
    // packages under one identity refuse.
    let mut admitted_by_identity: BTreeMap<String, &AdmittedModel> = BTreeMap::new();
    let mut selections_by_identity = BTreeMap::new();
    for model in &models {
        // The synthetic source package supplies checked object and
        // operation declarations; it is not a domain model selection.
        if model.alias() == Some("") {
            continue;
        }
        let selection = model.selection();
        if let Some(existing) = admitted_by_identity.get(&selection.identity) {
            if !existing.same_package(model) {
                return Err(vec![SemanticCheckRefusal {
                    location: root(Origin::Expression),
                    cause: Box::new(CheckCause::InternalFault(Box::new(
                        KeyFault::DuplicateModelSelection(selection.identity.clone()),
                    ))),
                }]);
            }
        } else {
            admitted_by_identity.insert(selection.identity.clone(), model);
            selections_by_identity.insert(selection.identity.clone(), selection.clone());
        }
    }
    let model_selections: Vec<_> = selections_by_identity.into_values().collect();
    // FR-094 (ADR-013 O-01): aliases that select one package version
    // share one model root; conflicting versions of one identity refuse.
    // FSpec FR-322 `model_root`: one key per selection, from the check's
    // identity limits, shared by the refinement headers and the emitter.
    let mut model_roots = Vec::with_capacity(model_selections.len());
    for selection in &model_selections {
        match model_root_key(selection) {
            Ok(key) => model_roots.push(key),
            Err(fault) => {
                return Err(vec![SemanticCheckRefusal {
                    location: root(Origin::Expression),
                    cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::ModelRootKey(
                        fault.to_string(),
                    )))),
                }]);
            }
        }
    }
    let model_root_locations = model_selections
        .iter()
        .map(|selection| {
            let alias = admitted_by_identity
                .get(&selection.identity)
                .and_then(|model| model.alias())
                .unwrap_or(&selection.identity);
            Location::root(Origin::TypeDeclaration {
                name: alias.to_owned(),
            })
        })
        .collect();
    if let Some((&index, _)) = self_model_clauses.range(self_functions.len()..).next() {
        return Err(vec![invalid_dispatch(
            root(Origin::Expression),
            InvalidDispatchDeclaration::ModelClauseOutOfRange { index },
        )]);
    }
    let model_clauses = self_model_clauses;
    let operation_bodies = checked_model_operation_bodies(&models, &model_clauses, &source);
    // FR-094: the object type `T` of each `Population<T>[N]` parameter,
    // from its resolved type form (the checked type carries only `N`).
    let mut population_targets: Vec<Vec<Option<filament_exact::EffectiveId>>> =
        Vec::with_capacity(self_functions.len());
    // The object type `T` of a `Population<T>[N]` result, likewise.
    let mut result_population_targets: Vec<Option<filament_exact::EffectiveId>> =
        Vec::with_capacity(self_functions.len());
    for (index, function) in self_functions.iter().enumerate() {
        let location = body_location(index, &function.name);
        let mut targets = Vec::with_capacity(function.parameters.len());
        for (_, form) in &function.parameters {
            match type_form::population_target(
                &scope.for_declaration(&function.name),
                form,
                &location,
            ) {
                Ok(target) => targets.push(target),
                Err(refusal) => refusals.push(refusal),
            }
        }
        population_targets.push(targets);
        match type_form::population_target(
            &scope.for_declaration(&function.name),
            &function.result,
            &location,
        ) {
            Ok(target) => result_population_targets.push(target),
            Err(refusal) => {
                refusals.push(refusal);
                result_population_targets.push(None);
            }
        }
    }
    if !refusals.is_empty() {
        return Err(refusals);
    }
    let drafts: Vec<(
        Signature,
        family::CheckedDeclarationBody,
        fsl_forms::DeclarationKind,
    )> = Vec::with_capacity(self_functions.len());
    checkin!(cx; contract_meter,limits,refusals,scope,self_dimension_equivalences,self_functions,self_held_extensions,self_hybrids,self_hyper_clauses,self_probabilistic,self_profile_selections,self_refinements,self_resolved_signatures,self_source_owners,self_state_clauses,self_synthesis_forms,self_temporal_clauses,self_time_sources,checked_syntheses,clause_declaration_spans,declaration_keys,dispatch_tables,drafts,embedding,extension_definitions,extension_selections,form_spans,function_parameter_spans,header_layers,model_clauses,model_inputs,model_names,model_non_owners,model_objects,model_owners,model_populations,model_root_locations,model_roots,model_selections,model_versions,models,object_nodes,object_types,operation_bodies,operation_effects,owner,owner_types,package_name,pending_types,population_bounds,population_keys,population_targets,predicate_names,protocol_population_types,protocol_profile,result_population_targets,signatures,site_spans,source,source_object_identity_fields,source_owners,source_packages,synthesis_nodes,synthesized_spans,temporal_subject_aliases,type_spans);
    Ok(())
}

pub(super) fn stage_function_drafts(cx: &mut Cx<'_>) -> Result<(), Vec<SemanticCheckRefusal>> {
    let cancel = &cx.cancel.get().clone();
    checkout!(cx; contract_meter,contract_meter_limits,dispatch_tables,drafts,limits,mode,model_clauses,model_function_bodies,models,owner,package_name,protocol_profile,refusals,regions,scope,self_clock_reading,self_function_modes,self_function_selections,self_function_sources,self_functions,self_hybrid_claims,self_hybrids,self_protocols,self_refinement_internals,self_refinement_support,self_refinements,self_source_owners,signatures,source_owners,synthesis_nodes);
    // ADR-012 §13.5, ADR-011 E7: every admitted declaration's claims,
    // read from the contract's `Checked` value before it is unpacked
    // into `drafts` below, and keyed by occurrence once lowering has
    // recorded every occurrence (`requirements`, below).
    let mut claims: Vec<claims::ValueClaim> = Vec::new();
    // Identity, the real typing/definedness verdict and one
    // success diagnostic are all produced through one call into the
    // checked-family contract's own `check` hook
    // (`family::ValueFunctionFamily::check`) -- not, as before this
    // ticket, identity alone through the contract with the real
    // typing/definedness verdict made separately by a `Typer` this loop
    // constructed and drove directly on the side. `check` itself now
    // calls `family::check_declaration_body`; this loop calls the
    // contract exactly once per declaration and reaches that verdict
    // only through it. Termination stays below, over every declaration's
    // own `calls` this loop collects: see `check_declaration_body`'s
    // own doc for why that one part cannot move the same way.
    // ADR-013 O-14/C-26: every admitted enum declaration becomes a
    // `CheckedTypeNode::Sum` identified by its `AdmittedEnumDeclaration::key()`,
    // and every admitted composite (below, once lowering has keyed it)
    // a `CheckedTypeNode::Composite` identified by its FR-092 key.
    // FR-092-AC-12: a declared composite's checked type node takes its
    // FR-092 key, which `check` mints below, and carries the caller's
    // handle as the declaration's kernel key.
    // Collected unordered and ranked once below ([`key_order`]), so no
    // insertion compares node keys.
    let mut type_nodes = Vec::new();
    for enum_binding in scope.enums() {
        let node = enum_binding.declaration.key();
        // Every case name here was already validated as
        // `^[A-Za-z_][A-Za-z0-9_]*$` and checked distinct from its
        // siblings when this `EnumBinding`'s own `AdmittedEnumDeclaration`/
        // `EnumMemberPreimage` were admitted (`value/enumeration.rs`'s
        // `EnumDeclarationPreimage::from_json`/`AdmittedEnumDeclaration::
        // admit_member`) -- an `EnumBinding` reaching `check` at all
        // already carries that guarantee, so re-deriving an
        // `Identifier`/`SumVariants` here cannot fail in production.
        // PR #300 review round 2 (HIGH-2): `expect` rather than a
        // silent `continue`/skip, so a genuine violation of that
        // upstream invariant is loud, not a quietly missing checked
        // type node (the review's own "or `expect`, if truly
        // unreachable" alternative for this exact site).
        let variants: Vec<identity::SumVariant> = enum_binding
            .members
            .iter()
            .map(|member| {
                Identifier::new(member.case().to_owned())
                    .map(identity::SumVariant::new)
                    .expect(
                        "an EnumBinding's own AdmittedEnumDeclaration/EnumMemberPreimage \
                             admission already validated every case name as an \
                             identifier before this declaration ever reached `check`",
                    )
            })
            .collect();
        let variants = identity::SumVariants::new(
            variants,
            enum_binding.declaration.declaration().is_ordered(),
        )
        .expect(
            "an EnumBinding's own AdmittedEnumDeclaration admission already refuses two \
                 members sharing one declared case name, and already refuses an \
                 unordered declaration whose members are not sorted by case, before \
                 this declaration ever reaches `check`",
        );
        type_nodes.push((
            node.clone(),
            identity::CheckedTypeNode::Sum { node, variants },
        ));
    }
    // `node_count` reads the same `CheckingLimits.nodes()` the `Typer`
    // below honors: it is the ceiling claim classification walks under,
    // not a stage-entry check. `Typer`'s counter (seeded from
    // `nodes_used` below) accumulates across every declaration in the
    // package against that bound and stops at the node whose entry
    // crosses it. `input_bytes` reads `CheckingLimits`' own dedicated
    // knob (`with_input_bytes`). `work_budget` has no `StageLimits`
    // field at all (PR #302 review finding 3): it is charged against
    // `contract_meter`'s own `work_units` bound instead, read from
    // `CheckingLimits::work_budget`. All three are NFR-011's finite
    // defaults unless a caller sets them. The mechanism is real
    // (`CheckContext::check_input_bytes` and a `cx.meter` charge for
    // `work_budget`) and is exercised directly against tight fixtures in
    // `fsl-eval/src/value/expression/family.rs`'s `family_contract_tests`.
    let contract_limits = crate::family::StageLimits {
        input_bytes: limits.input_bytes(),
        node_count: limits.nodes(),
    };
    // FR-319: a body's equality over a union is typed against the sealed
    // declaration, so each union is sealed under the node id of its type
    // node before any body is typed. A union's type closure needs no
    // body: a throwaway lowering over the declarations keys it. The
    // lowering below keys the same content, so it reaches the same ids.
    {
        let mut sealing_meter =
            filament_exact::Meter::new(contract_meter_limits).with_cancel(cancel.clone());
        let mut sealing_occurrences = family::OccurrenceMap::default();
        let mut sealing = lowering::Lowering::new_with_source_owners(
            &scope,
            &owner,
            &source_owners,
            &models,
            &dispatch_tables,
            scope.types().units().clone(),
            protocol_profile.as_ref(),
            0,
            &mut sealing_occurrences,
            &mut sealing_meter,
            &package_name,
        );
        let mut sealed_refusals = Vec::new();
        for declaration in scope.types().composites() {
            if matches!(
                declaration.shape(),
                filament_semantic_value::declaration::CompositeShape::Union(_)
            ) {
                if let Err(refusal) = sealing.composite_node(declaration.key()) {
                    sealed_refusals.push(refusal);
                }
            }
        }
        let nodes = sealing
            .finish(&lowering::generated_location())
            .map_err(|refusal| vec![refusal])?
            .composites;
        if !sealed_refusals.is_empty() {
            return Err(sealed_refusals);
        }
        if let Err(refusal) = scope.seal_unions(&nodes) {
            return Err(vec![refusal]);
        }
    }
    let mut contract_diagnostics = crate::family::DiagnosticSink::default();
    let mut contract_scopes = crate::family::ScopeStack::default();
    // PR #303 review round 3, finding F1: the running total of
    // `Expression` nodes every declaration admitted so far in this
    // package has consumed -- this loop's own state, read by each
    // iteration's `ValueDeclarations::nodes_used` and advanced from each
    // admitted declaration's own `CheckedDeclarationBody::nodes_used`,
    // restoring `CheckingLimits::new`'s documented, package-wide `nodes`
    // bound (see `check::family::check_declaration_body`'s own doc for
    // why this, not a `Cell` or a second call, is the mechanism).
    // The synthesis claim bodies are checked first and count against the
    // same package-wide bound (FR-255-AC-54).
    let mut nodes_used = seed_nodes_used(synthesis_nodes);
    // FR-218 "Requirements": each function's name and keyword, which a
    // `requires temporal` name that resolves to it names.
    let function_kinds: Vec<_> = self_functions
        .iter()
        .map(|function| (function.name.clone(), function.kind()))
        .collect();
    // FR-447: the bodies a hybrid term's calls are validated against,
    // kept before the function loop consumes the declarations.
    let hybrid_bodies: Vec<fsl_forms::Expression> =
        if self_hybrids.is_empty() && self_hybrid_claims.is_empty() {
            Vec::new()
        } else {
            self_functions
                .iter()
                .map(|function| function.body.clone())
                .collect()
        };
    // FR-952: a declared clause function is checked under `Linked`
    // whatever the requested mode; a function body, an operation `body`
    // clause function included, under the requested mode.
    let function_check_modes: BTreeMap<usize, CheckMode> = (0..self_functions.len())
        .map(|index| {
            let declared_clause = model_clauses
                .get(&index)
                .is_some_and(|clause| clause.kind != fsl_forms::DeclaredClauseKind::Body);
            (
                index,
                if declared_clause {
                    CheckMode::Linked
                } else {
                    self_function_modes
                        .get(&self_functions[index].name)
                        .copied()
                        .unwrap_or(mode)
                },
            )
        })
        .collect();
    for (index, function) in self_functions.into_iter().enumerate() {
        // FR-092 "Function nodes": the kind travels with the draft to
        // lowering, which keys a predicate's node `predicate`.
        let kind = function.kind();
        let location = body_location(index, &function.name);
        let measure_location = root(Origin::Measure {
            function: function.name.clone(),
            index,
        });
        let declarations = family::ValueDeclarations {
            scope: &scope,
            signatures: &signatures,
            own_signature: &signatures.as_slice()[index],
            dispatch_tables: &dispatch_tables,
            checking_limits: limits,
            complete_value: self_function_selections
                .get(&index)
                .is_some_and(state_clause::is_complete_value),
            mode: function_check_modes.get(&index).copied().unwrap_or(mode),
            model_scope: model_function_bodies
                .get(index)
                .copied()
                .unwrap_or(false)
                .then(|| {
                    check::NamedScope::of(
                        &models,
                        &scope,
                        self_function_sources.get(&index).and_then(Option::as_ref),
                    )
                }),
            // A model operation in the body selects the model family's
            // typing for that body, whether the function's declared
            // profile is value-complete or model-complete.
            derived_model_family: model_function_bodies.get(index).copied().unwrap_or(false),
            location: &location,
            measure_location: &measure_location,
            nodes_used,
            source_owner: self_function_sources.get(&index).cloned().flatten(),
            regions: Some(&regions),
            cancel: Some(cancel),
        };
        let mut contract_cx = crate::family::CheckContext::new(
            &declarations,
            contract_limits,
            &mut contract_meter,
            &mut contract_diagnostics,
            &mut contract_scopes,
        );
        match family::ValueFunctionFamily::check(&function, &mut contract_cx) {
            Ok(staged) => {
                // The real typing/definedness verdict travels out
                // through `Staged::into_value` itself (a `CheckedDeclaration`
                // carrying both the minted identity and the real checked
                // body -- PR #303 review, finding N3), not a side
                // channel: no `.expect(...)` unwrap of a slot `check`
                // might not have filled.
                let checked = staged.into_value();
                nodes_used = checked.body.nodes_used;
                if let Some(refusal) = layer::typed_equalities(
                    &checked.body.body,
                    self_function_selections.get(&index),
                    scope.types(),
                    function.spans().map(|spans| &spans.body),
                )
                .or_else(|| {
                    layer::typed_equalities(
                        checked.body.measure.as_ref()?,
                        self_function_selections.get(&index),
                        scope.types(),
                        function.spans().and_then(|spans| spans.measure.as_ref()),
                    )
                }) {
                    refusals.push(refusal);
                    continue;
                }
                // ADR-012 §13.5: read this declaration's claims before
                // `checked` is unpacked below.
                claims.extend(
                    family::ValueFunctionFamily::requirements(&checked)
                        .into_iter()
                        .map(|claim| claim.owned_by(&function.name)),
                );
                drafts.push((signatures.as_slice()[index].clone(), checked.body, kind));
            }
            // NFR-011: a reached stage limit stops checking.
            Err(StageFailure::Limit(limit)) => {
                refusals.push(SemanticCheckRefusal {
                    location: location.clone(),
                    cause: Box::new(limit_cause(&limit)),
                });
                return Err(refusals);
            }
            Err(StageFailure::LimitWithPayload(limit, _)) => {
                refusals.push(SemanticCheckRefusal {
                    location: location.clone(),
                    cause: Box::new(limit_cause(&limit)),
                });
                return Err(refusals);
            }
            Err(StageFailure::Cancelled(_)) => return Err(refusals),
            Err(StageFailure::Fault(fault)) => {
                refusals.push(SemanticCheckRefusal {
                    location: location.clone(),
                    cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
                        fault,
                    )))),
                });
                return Err(refusals);
            }
            Err(StageFailure::Refused(refusal)) => {
                let exhausted = matches!(refusal.cause.as_ref(), CheckCause::ResourceExhausted(_));
                refusals.push(refusal);
                if exhausted {
                    return Err(refusals);
                }
            }
            Err(StageFailure::RefusedWithPayload(refusal, _)) => {
                let exhausted = matches!(refusal.cause.as_ref(), CheckCause::ResourceExhausted(_));
                refusals.push(*refusal);
                if exhausted {
                    return Err(refusals);
                }
            }
        }
    }
    if !refusals.is_empty() {
        // FR-136-AC-11: the function gate stops the unit before its
        // protocol clauses, but it does not suppress model-only
        // refinement refusals. Check every refinement in source order
        // without clause views; abstract protocol resolution and
        // protocol coverage remain deferred.
        let declared_refinements: std::collections::BTreeSet<&str> = self_refinements
            .iter()
            .map(|refinement| refinement.form.name.name.as_str())
            .collect();
        let internal_lists = refinement::ParsedLists::parse(
            self_refinement_internals.as_ref(),
            &declared_refinements,
        );
        for (owner, defect) in &internal_lists.defects {
            refusals.push(SemanticCheckRefusal {
                location: Location::root(Origin::Expression),
                cause: Box::new(CheckCause::Refinement(Edge::new(RefinementRefusal {
                    refinement: owner.clone().unwrap_or_default(),
                    span: fsl_foundation::Span { start: 0, end: 0 },
                    cause: RefinementCause::InternalList(defect.clone()),
                }))),
            });
        }
        for refinement in &self_refinements {
            let location = Location::root(Origin::Expression);
            let declarations = state_clause::ClauseDeclarations {
                unit: None,
                scope: &scope,
                signatures: &signatures,
                dispatch_tables: &dispatch_tables,
                models: &models,
                checking_limits: limits,
                location: &location,
                nodes_used,
                cancel: Some(cancel),
                staged: None,
                preconditions: &[],
            };
            let mut contract_cx = crate::family::CheckContext::new(
                &declarations,
                contract_limits,
                &mut contract_meter,
                &mut contract_diagnostics,
                &mut contract_scopes,
            )
            .with_source_owner(self_source_owners.get(&refinement.form.name.name).cloned());
            let env = refinement::RefinementEnv {
                support: self_refinement_support,
                lists: &internal_lists,
                protocols: &[],
                defer_abstract_protocol_resolution: true,
                clock_reading: &self_clock_reading,
            };
            let (checked, used) = refinement::check_refinement(
                refinement,
                &self_protocols,
                &declarations,
                &mut contract_cx,
                &env,
            );
            nodes_used = used;
            let found = match checked {
                refinement::RefinementCheck::Checked(_) => Vec::new(),
                refinement::RefinementCheck::Protocol(pending) => pending.into_refusals(),
                refinement::RefinementCheck::Refused(found) => found,
            };
            let stop = cancel.tripped().is_some()
                || found.iter().any(|refusal| {
                    matches!(refusal.cause.unwrapped(), CheckCause::ResourceExhausted(_))
                });
            refusals.extend(found);
            if stop {
                break;
            }
        }
        return Err(refusals);
    }
    checkin!(cx; contract_meter,contract_meter_limits,dispatch_tables,drafts,limits,mode,model_clauses,model_function_bodies,models,owner,package_name,protocol_profile,refusals,regions,scope,self_clock_reading,self_function_modes,self_function_selections,self_function_sources,self_hybrid_claims,self_hybrids,self_protocols,self_refinement_internals,self_refinement_support,self_refinements,self_source_owners,signatures,source_owners,synthesis_nodes,claims,contract_diagnostics,contract_limits,contract_scopes,function_check_modes,function_kinds,hybrid_bodies,nodes_used,type_nodes);
    Ok(())
}

pub(super) fn stage_state_clauses_and_contracts(
    cx: &mut Cx<'_>,
) -> Result<(), Vec<SemanticCheckRefusal>> {
    let cancel = &cx.cancel.get().clone();
    checkout!(cx; contract_diagnostics,contract_limits,contract_meter,contract_scopes,dispatch_tables,drafts,limits,model_inputs,models,nodes_used,pending_types,refusals,scope,self_alias_names,self_operation_clauses,self_source_owners,self_state_clauses,self_terminals,self_type_invariants,signatures,site_spans,type_spans);
    // FR-104: each state clause, checked through the `ProtocolClause`
    // family's own contract once every function signature is known (a
    // clause body may call a function), against the same package-wide
    // node total and contract meter.
    let state_clause_names: Vec<(String, fsl_foundation::Span)> = self_state_clauses
        .iter()
        .map(|clause| (clause.name.clone(), clause.name_span))
        .collect();
    let state_clause_forms = self_state_clauses;
    let mut typed_clauses: Vec<(usize, state_clause::TypedStateClause)> =
        Vec::with_capacity(state_clause_forms.len());
    // FR-185: every read of an operation parameter by a checked
    // precondition, so a read of a random parameter refuses.
    let mut precondition_reads = Vec::new();
    let clause_order: Vec<usize> = (0..state_clause_forms.len())
        .filter(|index| {
            state_clause_forms[*index].kind
                == filament_semantic_value::temporal::StateClauseKind::Precondition
        })
        .chain((0..state_clause_forms.len()).filter(|index| {
            state_clause_forms[*index].kind
                != filament_semantic_value::temporal::StateClauseKind::Precondition
        }))
        .collect();
    let mut clause_refusals: Vec<(usize, std::ops::Range<usize>)> = Vec::new();
    let loop_start = refusals.len();
    let mut stopped_at: Option<usize> = None;
    let redefinition_family = model_inputs
        .as_ref()
        .map_or_else(BTreeSet::new, |(selected, _, _)| {
            redefinition_family_keys(selected)
        });
    let mut operation_precondition_facts: BTreeMap<
        (
            filament_exact::EffectiveId,
            filament_checked::key::DeclarationKey,
        ),
        Vec<facts::CheckedFacts>,
    > = BTreeMap::new();
    for index in clause_order {
        if stopped_at.is_some_and(|stopped| index > stopped) {
            continue;
        }
        if stopped_at.is_some() && cancel.tripped().is_some() {
            continue;
        }
        let clause = &state_clause_forms[index];
        let refusals_before = refusals.len();
        'clause: {
            let location = clause_location(index, &clause.name);
            let preconditions = clause_preconditions(
                clause.kind,
                &clause.context,
                clause.operation_key.as_ref(),
                &redefinition_family,
                &operation_precondition_facts,
            );
            let declarations = state_clause::ClauseDeclarations {
                unit: self_source_owners.get(&format!("state_clause:{index}")),
                scope: &scope,
                signatures: &signatures,
                dispatch_tables: &dispatch_tables,
                models: &models,
                checking_limits: limits,
                location: &location,
                nodes_used,
                cancel: Some(cancel),
                staged: pending_types.as_ref(),
                preconditions,
            };
            let mut contract_cx = crate::family::CheckContext::new(
                &declarations,
                contract_limits,
                &mut contract_meter,
                &mut contract_diagnostics,
                &mut contract_scopes,
            );
            match state_clause::ProtocolClauseFamily::check(clause, &mut contract_cx) {
                Ok(staged) => {
                    let checked = staged.into_value();
                    nodes_used = checked.nodes_used;
                    if let Some(refusal) = layer::typed_equalities(
                        &checked.body,
                        Some(&clause.selection),
                        scope.types(),
                        Some(&clause.spans.body),
                    ) {
                        refusals.push(refusal);
                        break 'clause;
                    }
                    if let (
                        filament_semantic_value::temporal::StateClauseKind::Precondition,
                        Some(operation),
                    ) = (clause.kind, &clause.operation)
                    {
                        precondition_reads.extend(probabilistic::precondition_reads(
                            operation,
                            &checked.parameters,
                            checked.body.root(),
                            &probabilistic::PreconditionSite::Clause(clause.name.clone()),
                        ));
                    }
                    if let (
                        filament_semantic_value::temporal::StateClauseKind::Precondition,
                        Some(operation_key),
                    ) = (clause.kind, &clause.operation_key)
                    {
                        operation_precondition_facts
                            .entry((clause.context.clone(), operation_key.clone()))
                            .or_default()
                            .push(checked.facts.clone());
                    }
                    typed_clauses.push((index, checked));
                }
                Err(StageFailure::Limit(limit)) => {
                    refusals.push(SemanticCheckRefusal {
                        location,
                        cause: Box::new(limit_cause(&limit)),
                    });
                    if cancel.tripped().is_some() {
                        stopped_at = stopped_at_or(stopped_at, index);
                    }
                }
                Err(StageFailure::LimitWithPayload(limit, _)) => {
                    refusals.push(SemanticCheckRefusal {
                        location,
                        cause: Box::new(limit_cause(&limit)),
                    });
                    if cancel.tripped().is_some() {
                        stopped_at = stopped_at_or(stopped_at, index);
                    }
                }
                Err(StageFailure::Cancelled(_)) => {
                    stopped_at.get_or_insert(index);
                }
                Err(StageFailure::Fault(fault)) => {
                    refusals.push(SemanticCheckRefusal {
                        location: location.clone(),
                        cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
                            fault,
                        )))),
                    });
                    stopped_at = stopped_at_or(stopped_at, index);
                }
                Err(StageFailure::Refused(refusal)) => {
                    let exhausted =
                        matches!(refusal.cause.as_ref(), CheckCause::ResourceExhausted(_));
                    refusals.push(refusal);
                    if exhausted {
                        stopped_at = stopped_at_or(stopped_at, index);
                    }
                }
                Err(StageFailure::RefusedWithPayload(refusal, _)) => {
                    let exhausted =
                        matches!(refusal.cause.as_ref(), CheckCause::ResourceExhausted(_));
                    refusals.push(*refusal);
                    if exhausted {
                        stopped_at = stopped_at_or(stopped_at, index);
                    }
                }
            }
        }
        clause_refusals.push((
            index,
            refusals_before - loop_start..refusals.len() - loop_start,
        ));
    }
    typed_clauses.sort_by_key(|(index, _)| *index);
    let typed_clauses: Vec<state_clause::TypedStateClause> =
        typed_clauses.into_iter().map(|(_, typed)| typed).collect();
    let clause_stage = refusals.split_off(loop_start);
    refusals.extend(refusals_in_source_order(
        clause_stage,
        clause_refusals,
        stopped_at,
    ));
    if stopped_at.is_some() {
        return Err(refusals);
    }
    // FR-103: each kept operation `requires`/`ensures`, checked as a
    // Boolean under the clause kind its position gives. A kept clause
    // adds no checked state clause, claim or requirement record: it
    // yields a refusal or nothing.
    let mut operation_clauses = Vec::with_capacity(self_operation_clauses.len());
    for clause in &self_operation_clauses {
        let location = clause.location();
        let declarations = state_clause::ClauseDeclarations {
            unit: None,
            scope: &scope,
            signatures: &signatures,
            dispatch_tables: &dispatch_tables,
            models: &models,
            checking_limits: limits,
            location: &location,
            nodes_used,
            cancel: Some(cancel),
            staged: None,
            preconditions: &[],
        };
        let mut contract_cx = crate::family::CheckContext::new(
            &declarations,
            contract_limits,
            &mut contract_meter,
            &mut contract_diagnostics,
            &mut contract_scopes,
        );
        match state_clause::check_operation_clause(clause, &declarations, &mut contract_cx) {
            Ok(checked) => {
                nodes_used = checked.nodes_used;
                if clause.clause.kind
                    == filament_semantic_value::location::OperationClauseKind::Requires
                {
                    precondition_reads.extend(probabilistic::precondition_reads(
                        &clause.operation,
                        &checked.parameters,
                        checked.body.root(),
                        &probabilistic::PreconditionSite::Requires(clause.clause.position),
                    ));
                }
                operation_clauses.push(operation_clause::checked_operation_clause(
                    clause,
                    checked,
                    &scope.facts,
                ));
            }
            Err(refusal) => {
                let exhausted = matches!(refusal.cause.as_ref(), CheckCause::ResourceExhausted(_));
                refusals.push(refusal);
                if exhausted || cancel.tripped().is_some() {
                    return Err(refusals);
                }
            }
        }
    }
    // FR-366: each type-level invariant, checked as a Boolean invariant
    // whose `self` is a value of its owner. A checked invariant adds no
    // declaration, claim or requirement record; its body is kept for
    // evaluation per value.
    let mut type_invariants = Vec::with_capacity(self_type_invariants.len());
    let mut type_invariant_carried = Vec::with_capacity(self_type_invariants.len());
    let function_bodies: Vec<&filament_checked::CheckedBody> =
        drafts.iter().map(|(_, body, _)| &body.body).collect();
    for invariant in &self_type_invariants {
        type_spans.insert(
            lowering::type_invariant_site(&invariant.invariant.clause),
            invariant.span,
        );
        type_spans.insert(
            lowering::type_invariant_expression_site(&invariant.invariant.clause),
            invariant.span,
        );
        let location = lowering::type_invariant_expression_location(&invariant.invariant.clause);
        let declarations = state_clause::ClauseDeclarations {
            unit: None,
            scope: &scope,
            signatures: &signatures,
            dispatch_tables: &dispatch_tables,
            models: &models,
            checking_limits: limits,
            location: &location,
            nodes_used,
            cancel: Some(cancel),
            staged: None,
            preconditions: &[],
        };
        let mut contract_cx = crate::family::CheckContext::new(
            &declarations,
            contract_limits,
            &mut contract_meter,
            &mut contract_diagnostics,
            &mut contract_scopes,
        );
        match state_clause::check_type_invariant(
            invariant,
            &declarations,
            &function_bodies,
            &mut contract_cx,
        ) {
            Ok((checked, used)) => {
                nodes_used = used;
                type_invariants.push(checked);
                type_invariant_carried.push(invariant.carried);
            }
            Err(refusal) => {
                let exhausted = matches!(
                    refusal.type_invariant_cause(),
                    Some(CheckCause::ResourceExhausted(_))
                );
                refusals.push(refusal);
                if exhausted || cancel.tripped().is_some() {
                    return Err(refusals);
                }
            }
        }
    }
    // FR-124: each `terminal` declaration, a `when` predicate checked as a
    // Boolean invariant (FR-104). A model with no declaration is checked
    // to `TerminalDeclaration::None`.
    let mut terminals = Vec::new();
    for (index, terminal) in self_terminals.iter().enumerate() {
        // FR-411: the declaration and its predicate are located at
        // declaration sites, so the emitted node's occurrences resolve.
        type_spans.insert(
            lowering::terminal_site(index, lowering::TerminalSite::Claim),
            terminal.span,
        );
        let location = lowering::terminal_location(index, lowering::TerminalSite::Predicate);
        if let terminal::TerminalClauseKind::When { predicate, .. } = &terminal.kind {
            site_spans.insert(
                lowering::terminal_site(index, lowering::TerminalSite::Predicate),
                predicate.spans.clone(),
            );
        }
        // STD-492: `terminal any` names no object type to hang its model
        // node on when the model declares none, so S4 would have no node
        // to write. Refused here until FSpec settles the node.
        if matches!(terminal.kind, terminal::TerminalClauseKind::Any)
            && !models.iter().any(|model| {
                model.alias() == Some(terminal.model.as_str())
                    && model.selection().identity == terminal.package
                    && model.terminal_object().is_some()
            })
        {
            refusals.push(SemanticCheckRefusal {
                location: location.clone(),
                cause: Box::new(CheckCause::TerminalWithoutObjectType {
                    name: terminal.name.clone(),
                    span: terminal.span,
                }),
            });
            continue;
        }
        let declarations = state_clause::ClauseDeclarations {
            unit: None,
            scope: &scope,
            signatures: &signatures,
            dispatch_tables: &dispatch_tables,
            models: &models,
            checking_limits: limits,
            location: &location,
            nodes_used,
            cancel: Some(cancel),
            staged: None,
            preconditions: &[],
        };
        let mut contract_cx = crate::family::CheckContext::new(
            &declarations,
            contract_limits,
            &mut contract_meter,
            &mut contract_diagnostics,
            &mut contract_scopes,
        )
        .with_source_owner(self_source_owners.get(&terminal.name).cloned());
        match terminal::check_terminal(index, terminal, &declarations, &mut contract_cx) {
            Ok((declaration, slot_names, used)) => {
                nodes_used = used;
                terminals.push(terminal::TerminalDraft {
                    model: terminal.model.clone(),
                    package: terminal.package.clone(),
                    name: Some(terminal.name.clone()),
                    declaration,
                    slot_names,
                    occurrence: None,
                });
            }
            Err(refusal) => {
                let exhausted =
                    matches!(refusal.cause.unwrapped(), CheckCause::ResourceExhausted(_));
                refusals.push(refusal);
                if exhausted || cancel.tripped().is_some() {
                    return Err(refusals);
                }
            }
        }
    }
    // FR-480-AC-22: a record per package under an alias, since two units
    // may bind one alias to two packages.
    for (alias, kind) in &self_alias_names {
        if *kind != AliasKind::Model {
            continue;
        }
        let mut packages: Vec<&String> = models
            .iter()
            .filter(|model| model.alias() == Some(alias.as_str()))
            .map(|model| &model.selection().identity)
            .collect();
        packages.sort();
        packages.dedup();
        if packages.is_empty() && !terminals.iter().any(|terminal| terminal.model == *alias) {
            refusals.push(SemanticCheckRefusal {
                location: Location::root(Origin::Expression),
                cause: Box::new(CheckCause::InternalFault(Box::new(
                    KeyFault::MissingAdmittedModel(alias.clone()),
                ))),
            });
            return Err(refusals);
        }
        for package in packages {
            if terminals
                .iter()
                .any(|terminal| terminal.model == *alias && terminal.package == *package)
            {
                continue;
            }
            terminals.push(terminal::TerminalDraft {
                model: alias.clone(),
                package: package.clone(),
                name: None,
                declaration: filament_checked::model::terminal::TerminalDeclaration::None,
                slot_names: Vec::new(),
                occurrence: None,
            });
        }
    }
    terminals
        .sort_by(|left, right| (&left.model, &left.package).cmp(&(&right.model, &right.package)));
    checkin!(cx; contract_diagnostics,contract_limits,contract_meter,contract_scopes,dispatch_tables,drafts,limits,model_inputs,models,nodes_used,pending_types,refusals,scope,self_alias_names,self_operation_clauses,self_source_owners,self_terminals,self_type_invariants,signatures,site_spans,type_spans,operation_clauses,precondition_reads,state_clause_forms,state_clause_names,terminals,type_invariant_carried,type_invariants,typed_clauses);
    Ok(())
}

pub(super) fn stage_timed_models(cx: &mut Cx<'_>) -> Result<(), Vec<SemanticCheckRefusal>> {
    let cancel = &cx.cancel.get().clone();
    checkout!(cx; contract_diagnostics,contract_limits,contract_meter,contract_scopes,dispatch_tables,header_layers,limits,models,nodes_used,refusals,scope,signatures,site_spans,state_clause_forms,timed_drafts);
    // FR-230: each timed model's guard parts, time invariants and
    // `urgent when` predicates, each typed as a Boolean over the state.
    let mut timed_models = {
        let location = Location::root(Origin::Expression);
        let declarations = state_clause::ClauseDeclarations {
            unit: None,
            scope: &scope,
            signatures: &signatures,
            dispatch_tables: &dispatch_tables,
            models: &models,
            checking_limits: limits,
            location: &location,
            nodes_used,
            cancel: Some(cancel),
            staged: None,
            preconditions: &[],
        };
        let mut contract_cx = crate::family::CheckContext::new(
            &declarations,
            contract_limits,
            &mut contract_meter,
            &mut contract_diagnostics,
            &mut contract_scopes,
        );
        let checking = timed_model::Checking {
            declarations: &declarations,
            state_clauses: &state_clause_forms,
            complete_value: crate::value::layer::HeaderLayer::closure(&header_layers)
                .contains(&crate::value::layer::HeaderLayer::ValueComplete),
            presence_places: &[],
        };
        match timed_model::check(timed_drafts, &checking, &mut contract_cx) {
            Ok((checked, used)) => {
                nodes_used = used;
                checked
            }
            Err(refusal) => {
                let exhausted =
                    matches!(refusal.cause.unwrapped(), CheckCause::ResourceExhausted(_));
                refusals.push(refusal);
                if exhausted || cancel.tripped().is_some() {
                    return Err(refusals);
                }
                Vec::new()
            }
        }
    };
    // FR-230: each `urgent when` predicate S3 lowers is located at its own
    // site, so its nodes' occurrences resolve.
    for model in &mut timed_models {
        for (_, predicate) in model.urgency_predicates() {
            for (site, spans) in &predicate.sites {
                site_spans.insert(site.clone(), spans.clone());
            }
        }
        // FR-230, FSpec FR-322 "Clause nodes": so is each guard part's
        // and time invariant's predicate.
        for (site, spans) in model.predicate_sites() {
            site_spans.insert(site.clone(), spans.clone());
        }
    }
    checkin!(cx; contract_diagnostics,contract_limits,contract_meter,contract_scopes,dispatch_tables,header_layers,limits,models,nodes_used,refusals,scope,signatures,site_spans,state_clause_forms,timed_models);
    Ok(())
}

pub(super) fn stage_refinements_and_protocols(
    cx: &mut Cx<'_>,
) -> Result<(), Vec<SemanticCheckRefusal>> {
    let cancel = &cx.cancel.get().clone();
    checkout!(cx; continue_state_clause_refusals,contract_diagnostics,contract_limits,contract_meter,contract_scopes,dispatch_tables,function_kinds,independent_protocols,limits,model_inputs,model_roots,model_selections,model_versions,models,nodes_used,package_name,pending_types,protocol_check_refusals,protocol_profile,refusals,regions,scope,self_alias_names,self_clock_reading,self_native_names,self_profile_selections,self_protocol_attempts,self_protocols,self_refinement_internals,self_refinement_support,self_refinements,self_source_owners,self_state_graph_claims,self_temporal_clauses,self_terminals,signatures,state_clause_forms,typed_clauses,unit_refusals);
    // FR-135 to FR-137: each `refinement` declaration, its rows typed as
    // state-clause bodies over the concrete object. FR-147: the
    // `refinement_internals` value is parsed once. A refinement over a
    // concrete protocol is checked in full except for the rows the
    // protocol clause decides, which wait for the clause (FR-136 "Order
    // of the checks"); one whose abstract side is a protocol subject
    // waits for the checked protocol clauses as a whole; its refusals do
    // not stop the unit before the clauses are checked.
    let declared_refinements: std::collections::BTreeSet<&str> = self_refinements
        .iter()
        .map(|refinement| refinement.form.name.name.as_str())
        .collect();
    let internal_lists =
        refinement::ParsedLists::parse(self_refinement_internals.as_ref(), &declared_refinements);
    // The defects of the `refinement_internals` value are reported
    // whatever the support set says and whatever else the stage refuses.
    for (owner, defect) in &internal_lists.defects {
        refusals.push(SemanticCheckRefusal {
            location: Location::root(Origin::Expression),
            cause: Box::new(CheckCause::Refinement(Edge::new(RefinementRefusal {
                refinement: owner.clone().unwrap_or_default(),
                span: fsl_foundation::Span { start: 0, end: 0 },
                cause: RefinementCause::InternalList(defect.clone()),
            }))),
        });
    }
    let mut refinement_slots: Vec<Option<RefinementDraft>> = std::iter::repeat_with(|| None)
        .take(self_refinements.len())
        .collect();
    let mut protocol_refinements = Vec::new();
    // One refinement checked over the protocol clauses given: none
    // before the clauses are checked.
    macro_rules! check_one_refinement {
        ($index:expr, $refinement:expr, $views:expr, $defer_abstract:expr) => {{
            let location = Location::root(Origin::Expression);
            let declarations = state_clause::ClauseDeclarations {
                unit: None,
                scope: &scope,
                signatures: &signatures,
                dispatch_tables: &dispatch_tables,
                models: &models,
                checking_limits: limits,
                location: &location,
                nodes_used,
                cancel: Some(cancel),
                staged: None,
                preconditions: &[],
            };
            let mut contract_cx = crate::family::CheckContext::new(
                &declarations,
                contract_limits,
                &mut contract_meter,
                &mut contract_diagnostics,
                &mut contract_scopes,
            )
            .with_source_owner(self_source_owners.get(&$refinement.form.name.name).cloned());
            let env = refinement::RefinementEnv {
                support: self_refinement_support,
                lists: &internal_lists,
                protocols: $views,
                defer_abstract_protocol_resolution: $defer_abstract,
                clock_reading: &self_clock_reading,
            };
            let (checked, used) = refinement::check_refinement(
                $refinement,
                &self_protocols,
                &declarations,
                &mut contract_cx,
                &env,
            );
            nodes_used = used;
            // A limit or a cancellation stops the unit at a refusal, as
            // every other declaration's does.
            let (found, stop) = match checked {
                refinement::RefinementCheck::Checked(checked) => {
                    refinement_slots[$index] = Some(*checked);
                    (Vec::new(), false)
                }
                refinement::RefinementCheck::Protocol(pending) => {
                    let stop = pending.exhausted() || cancel.tripped().is_some();
                    protocol_refinements.push(($index, *pending));
                    (Vec::new(), stop)
                }
                refinement::RefinementCheck::Refused(found) => {
                    let stop = cancel.tripped().is_some()
                        || found.iter().any(|refusal| {
                            matches!(refusal.cause.unwrapped(), CheckCause::ResourceExhausted(_))
                        });
                    (found, stop)
                }
            };
            refusals.extend(found);
            if stop {
                refusals.extend(
                    protocol_refinements
                        .into_iter()
                        .flat_map(|(_, pending)| pending.into_refusals()),
                );
                return Err(refusals);
            }
        }};
    }
    let is_protocol_subject = |refinement: &RefinementDeclaration| {
        matches!(
            refinement.form.abstract_side,
            fsl_forms::AbstractSideForm::Protocol { .. }
        )
    };
    for (index, refinement) in self_refinements.iter().enumerate() {
        if !is_protocol_subject(refinement) {
            check_one_refinement!(index, refinement, &[], false);
        }
    }
    // A protocol subject's own refusals are reported with the unit's
    // other refusals, whichever stage stops the unit before its clause is
    // checked (FR-136-AC-8).
    if !refusals.is_empty() {
        // FR-136: even though the unit cannot check protocol clauses,
        // protocol-abstract refinements still check their model-only
        // headers and rows. Their abstract protocol name is unresolved
        // only because clause checking is deferred, so suppress that
        // one refusal until the normal protocol pass can resolve it.
        for (index, refinement) in self_refinements.iter().enumerate() {
            if is_protocol_subject(refinement) {
                check_one_refinement!(index, refinement, &[], true);
            }
        }
        if continue_state_clause_refusals
            && refusals
                .iter()
                .all(|refusal| matches!(refusal.location.origin, Origin::StateClause { .. }))
        {
            unit_refusals.append(&mut refusals);
            // The continuation graph is only used to finish independent
            // protocol checks. Do not carry a refused clause without its
            // typed/lowered counterpart into requirement keying below.
            // The package is refused at the unit boundary, so omitting
            // these clauses from this temporary graph cannot emit them.
            state_clause_forms.clear();
            typed_clauses.clear();
        } else {
            let deferred = std::mem::take(&mut protocol_refinements)
                .into_iter()
                .flat_map(|(_, pending)| pending.into_refusals())
                .collect();
            return Err(with_deferred(refusals, deferred));
        }
    }
    // FR-220: the model's views, for the symbolic footprints the access
    // classification of a protocol's `parallel` attempts reads.
    let access_views: Option<Vec<crate::model::normalize::EffectiveView>> = model_inputs
        .as_ref()
        .filter(|_| {
            self_protocols.iter().any(|protocol| {
                !protocol.parallels.is_empty()
                    || protocol
                        .attempts
                        .iter()
                        .any(|attempt| attempt.ordering.is_some())
            })
        })
        .map(|(selected, _, _)| selected.iter().map(|model| model.view.clone()).collect());
    if let Some((selected, _, mut model_meter)) = model_inputs {
        match model_conformance::check(
            &selected,
            &mut model_meter,
            &models,
            &state_clause_forms,
            &typed_clauses,
            pending_types.as_mut().map(std::cell::RefCell::get_mut),
        ) {
            Ok(()) => {}
            Err(model_conformance::StageDenial::Pending(failure)) => {
                let deferred = std::mem::take(&mut protocol_refinements)
                    .into_iter()
                    .flat_map(|(_, pending)| pending.into_refusals())
                    .collect();
                return Err(with_deferred(
                    vec![SemanticCheckRefusal {
                        location: root(Origin::Expression),
                        cause: Box::new(pending_refusal(failure)),
                    }],
                    deferred,
                ));
            }
            Err(model_conformance::StageDenial::MissingModel(identity)) => {
                let deferred = std::mem::take(&mut protocol_refinements)
                    .into_iter()
                    .flat_map(|(_, pending)| pending.into_refusals())
                    .collect();
                return Err(with_deferred(
                    vec![SemanticCheckRefusal {
                        location: root(Origin::Expression),
                        cause: Box::new(CheckCause::InternalFault(Box::new(
                            KeyFault::MissingAdmittedModel(identity),
                        ))),
                    }],
                    deferred,
                ));
            }
            Err(model_conformance::StageDenial::Incomplete(incomplete)) => {
                let deferred = std::mem::take(&mut protocol_refinements)
                    .into_iter()
                    .flat_map(|(_, pending)| pending.into_refusals())
                    .collect();
                return Err(with_deferred(
                    vec![SemanticCheckRefusal {
                        location: root(Origin::Expression),
                        cause: Box::new(CheckCause::ModelIncomplete(incomplete)),
                    }],
                    deferred,
                ));
            }
            Err(model_conformance::StageDenial::Refused(failures)) => {
                let deferred = std::mem::take(&mut protocol_refinements)
                    .into_iter()
                    .flat_map(|(_, pending)| pending.into_refusals())
                    .collect();
                return Err(with_deferred(
                    failures
                        .into_iter()
                        .map(|failure| SemanticCheckRefusal {
                            location: root(Origin::Expression),
                            cause: Box::new(CheckCause::ModelConformance(Box::new(failure))),
                        })
                        .collect(),
                    deferred,
                ));
            }
        }
    }
    // FR-110: the staged type admission completes only after the
    // conformance stage found every model redefinition conforming, and
    // before dispatch linking or sealing.
    if let Some(pending) = pending_types.take().map(std::cell::RefCell::into_inner) {
        if let Err(failure) = pending.complete() {
            let deferred = std::mem::take(&mut protocol_refinements)
                .into_iter()
                .flat_map(|(_, pending)| pending.into_refusals())
                .collect();
            return Err(with_deferred(
                vec![SemanticCheckRefusal {
                    location: root(Origin::Expression),
                    cause: Box::new(type_admission(failure)),
                }],
                deferred,
            ));
        }
    }
    // FR-113: each protocol declaration's scoped anchors, resolved
    // through its nested control scopes (`check::protocol_clause`), and
    // its binders checked against the package's own aliases and native
    // declarations (`scope`, `signatures`) for the no-shadowing rule.
    // FR-114: each `attempt`'s own `contracts` list, bound
    // against its already-resolved operation (`self_protocol_attempts`)
    // and the unit's own checked state clauses (`state_clause_forms`).
    // Independent of every other declaration kind otherwise: a
    // protocol's own content is checked from its own form alone.
    // Once those pass and the control tree and its causal edges compile
    // (FR-218), `protocol_clause::content` checks the rest -- the `using`
    // aliases, roles, node roles and owners, and binder types -- and
    // refuses `unsupported_construct`/`not-yet-implemented` at any
    // construct no checker reads yet (a `predicate` join).
    // `protocol_requirement::check` binds each `requires temporal` and
    // `protocol_relationship::check` each `relationship` (FR-218).
    // `protocol_slots::check` checks every body, guard, `visible` entry,
    // loop proof, `related by` end, replicated role lifetime and the
    // `terminal when` predicate over its readable binders, and
    // `protocol_controls::check` the channels with their FIFO keys,
    // messages, joins and `terminal`/`scheduling` members (FR-218). A
    // protocol compiles only when every part is checked.
    let mut checked_protocols = Vec::with_capacity(self_protocols.len());
    let mut protocol_bindings = Vec::with_capacity(self_protocols.len());
    // The selected protocol profile, which the structural refusals of a
    // protocol's control tree name (FR-218, FR-381).
    let protocol_profile_identity = protocol_profile
        .as_ref()
        .map(|definition| definition.identity.clone());
    // FR-218 "Requirements": the unit's declarations a `requires
    // temporal` name resolves among, each other kind by its keyword.
    let unit_declarations = protocol_requirement::UnitDeclarations::new(
        &self_temporal_clauses,
        &self_protocols,
        state_clause_forms
            .iter()
            .map(|clause| {
                (
                    clause.name.as_str(),
                    protocol_requirement::UnitDeclarationKind::Other(match clause.kind {
                        filament_semantic_value::temporal::StateClauseKind::Invariant => {
                            "invariant"
                        }
                        filament_semantic_value::temporal::StateClauseKind::Constraint => {
                            "constraint"
                        }
                        filament_semantic_value::temporal::StateClauseKind::Precondition => "pre",
                        filament_semantic_value::temporal::StateClauseKind::Postcondition => "post",
                    }),
                )
            })
            .chain(function_kinds.iter().map(|(name, kind)| {
                (
                    name.as_str(),
                    protocol_requirement::UnitDeclarationKind::Callable(*kind),
                )
            }))
            .chain(self_terminals.iter().map(|terminal| {
                (
                    terminal.name.as_str(),
                    protocol_requirement::UnitDeclarationKind::Other("terminal"),
                )
            }))
            .chain(self_state_graph_claims.iter().map(|claim| {
                (
                    claim.form.name.name.as_str(),
                    protocol_requirement::UnitDeclarationKind::Other("claim"),
                )
            }))
            .chain(self_native_names.iter().map(|name| {
                (
                    name.as_str(),
                    protocol_requirement::UnitDeclarationKind::Other("dimension or unit"),
                )
            }))
            .chain(scope.type_names().map(|name| {
                (
                    name,
                    protocol_requirement::UnitDeclarationKind::Other("type"),
                )
            })),
    );
    // The clauses whose own checks refused something, which a refinement
    // does not resolve against (FR-147 "Abstract side"), and each
    // protocol's place among the checked ones: a refinement over a
    // refused clause reports the clause's refusals alone (FR-136 "Order
    // of the checks").
    let mut refused_protocols: std::collections::BTreeSet<&str> = std::collections::BTreeSet::new();
    let mut protocol_places: Vec<Option<usize>> = Vec::with_capacity(self_protocols.len());
    let mut protocol_refused: Vec<bool> = Vec::with_capacity(self_protocols.len());
    // The header's temporal profiles with their aliases, in source order:
    // an `await` reads its clock role under one of them.
    let temporal_aliases: Vec<(&str, TemporalProfile)> = self_profile_selections
        .iter()
        .filter_map(|selection| {
            Some((
                selection.selection.alias.as_str(),
                crate::check::temporal_profile_from_identity(&selection.selection.identity)?,
            ))
        })
        .collect();
    let mut declared_protocol_names =
        std::collections::BTreeMap::<&str, Vec<fsl_foundation::Span>>::new();
    let mut reported_protocol_names = std::collections::BTreeSet::new();
    for (index, protocol) in self_protocols.iter().enumerate() {
        let refusals_before = refusals.len();
        let name = protocol.name.name.as_str();
        let loci = declared_protocol_names.entry(name).or_default();
        loci.push(protocol.name.span);
        if loci.len() > 1 {
            for &span in loci.iter() {
                if reported_protocol_names.insert((name, span.start, span.end)) {
                    refusals.push(SemanticCheckRefusal {
                        location: root(Origin::Expression),
                        cause: Box::new(CheckCause::ProtocolAnchor(Edge::new(
                            ProtocolAnchorCause::Ambiguous {
                                name: protocol.name.name.clone(),
                                loci: loci.clone(),
                                span,
                            },
                        ))),
                    });
                }
            }
        }
        let profile_refusals =
            protocol_clause::profile_uses(protocol, &self_alias_names, &self_profile_selections);
        let attempts = self_protocol_attempts
            .get(index)
            .map_or(&[][..], Vec::as_slice);
        let anchored = protocol_clause::check(
            protocol,
            &self_alias_names,
            &self_native_names,
            &scope,
            &signatures,
            &unit_declarations,
            attempts,
            &state_clause_forms,
            protocol_clause::Selections {
                protocol: protocol_profile_identity.as_deref(),
                temporal: &temporal_aliases,
                profiles: &self_profile_selections,
            },
        );
        // FR-381: the protocol's activation, captures and compensation
        // templates, through the clause checker over the names each
        // stage may read.
        let obligation_location = root(Origin::Expression);
        let obligation_declarations = state_clause::ClauseDeclarations {
            unit: self_source_owners.get(&protocol.name.name),
            scope: &scope,
            signatures: &signatures,
            dispatch_tables: &dispatch_tables,
            models: &models,
            checking_limits: limits,
            location: &obligation_location,
            nodes_used,
            cancel: Some(cancel),
            staged: None,
            preconditions: &[],
        };
        let mut obligation_cx = crate::family::CheckContext::new(
            &obligation_declarations,
            contract_limits,
            &mut contract_meter,
            &mut contract_diagnostics,
            &mut contract_scopes,
        )
        .with_source_owner(self_source_owners.get(&protocol.name.name).cloned());
        let obligations = protocol_obligation::check(
            protocol,
            anchored.as_ref().ok().map(|(checked, _)| checked),
            protocol_profile_identity.as_deref(),
            &temporal_aliases,
            &obligation_declarations,
            &mut obligation_cx,
        );
        match anchored {
            Ok((mut checked, bound)) => {
                refusals.extend(profile_refusals.into_iter().map(|(_, refusal)| refusal));
                let content =
                    protocol_clause::content(protocol, &self_alias_names, &scope, &models);
                let content_refused = !content.is_empty();
                refusals.extend(content);
                match protocol_requirement::check(
                    index,
                    &self_protocols,
                    &self_temporal_clauses,
                    &unit_declarations,
                ) {
                    Ok((requirements, spans)) => {
                        checked.requirements = requirements;
                        checked.requirement_spans = spans;
                    }
                    Err(requirement_refusals) => refusals.extend(requirement_refusals),
                }
                match protocol_memory::check_models(protocol, &checked.controls) {
                    Ok(memory) => checked.memory = memory,
                    Err(memory_refusals) => {
                        refusals.extend(memory_refusals.into_iter().map(|(_, refusal)| refusal))
                    }
                }
                match protocol_relationship::check(protocol, &models, &scope) {
                    Ok((relationships, spans)) => {
                        checked.relationships = relationships;
                        checked.relationship_spans = spans;
                    }
                    Err(relationship_refusals) => refusals.extend(
                        relationship_refusals
                            .into_iter()
                            .map(|(_, refusal)| refusal),
                    ),
                }
                match obligations {
                    protocol_obligation::Obligations::Checked(checked_obligations, used) => {
                        let protocol_obligation::ObligationsChecked {
                            obligations,
                            compensation_spans,
                            formed_units,
                        } = *checked_obligations;
                        checked.obligations = obligations;
                        checked.compensation_spans = compensation_spans;
                        checked.obligation_units = formed_units;
                        nodes_used = used;
                    }
                    protocol_obligation::Obligations::Refused(obligation_refusals) => {
                        refusals.extend(obligation_refusals);
                    }
                    // `content` refuses a declared type that does not
                    // resolve; with none refused the protocol would be
                    // compiled without its obligations.
                    protocol_obligation::Obligations::Unresolved if !content_refused => {
                        refusals.push(protocol_obligation::unresolved_fault());
                    }
                    protocol_obligation::Obligations::Unresolved => {}
                }
                // FR-218: every slot of the `run` tree and `finish`,
                // over the binders readable at it, after the
                // obligations' node total.
                let slot_declarations = state_clause::ClauseDeclarations {
                    nodes_used,
                    ..obligation_declarations
                };
                let mut slot_cx = crate::family::CheckContext::new(
                    &slot_declarations,
                    contract_limits,
                    &mut contract_meter,
                    &mut contract_diagnostics,
                    &mut contract_scopes,
                )
                .with_source_owner(self_source_owners.get(&protocol.name.name).cloned());
                match protocol_slots::check(
                    protocol,
                    &checked,
                    &bound,
                    &slot_declarations,
                    &mut slot_cx,
                    &regions,
                    protocol_profile_identity.as_deref(),
                ) {
                    protocol_slots::Slots::Checked(slots, used) => {
                        checked.slots = *slots;
                        nodes_used = used;
                    }
                    protocol_slots::Slots::Refused(slot_refusals) => {
                        refusals.extend(slot_refusals);
                    }
                    // `content` refuses a binder type that does not
                    // resolve and an owner that is no role; with none
                    // refused the protocol would be compiled without
                    // its slots.
                    protocol_slots::Slots::Unresolved if !content_refused => {
                        refusals.push(protocol_obligation::unresolved_fault());
                    }
                    protocol_slots::Slots::Unresolved => {}
                }
                // FR-218: the protocol's channels, joins and
                // `terminal`/`scheduling` members.
                let control_declarations = state_clause::ClauseDeclarations {
                    nodes_used,
                    ..obligation_declarations
                };
                let mut control_cx = crate::family::CheckContext::new(
                    &control_declarations,
                    contract_limits,
                    &mut contract_meter,
                    &mut contract_diagnostics,
                    &mut contract_scopes,
                )
                .with_source_owner(self_source_owners.get(&protocol.name.name).cloned());
                match protocol_controls::check(
                    protocol,
                    &self_alias_names,
                    &checked.relationships,
                    &checked.roles,
                    &models,
                    &control_declarations,
                    &mut control_cx,
                ) {
                    Ok((channels, spans, used)) => {
                        checked.channels = channels;
                        checked.channel_spans = spans;
                        checked.owners = protocol_clause::owners(protocol, &checked);
                        nodes_used = used;
                    }
                    Err(control_refusals) => refusals.extend(control_refusals),
                }
                let protocol_refused = refusals.len() > refusals_before;
                if protocol_refused {
                    refused_protocols.insert(protocol.name.name.as_str());
                    protocol_check_refusals.push(ProtocolCheckRefusal {
                        declaration: protocol.name.name.clone(),
                        source_index: index,
                        declaration_span: protocol.name.span,
                        refusals: refusals.split_off(refusals_before),
                    });
                    protocol_places.push(None);
                } else {
                    protocol_bindings.push(bound);
                    protocol_places.push(Some(checked_protocols.len()));
                    checked_protocols.push(checked);
                }
            }
            Err(protocol_refusals) => {
                protocol_places.push(None);
                let mut owned_refusals: Vec<SemanticCheckRefusal> = profile_refusals
                    .into_iter()
                    .map(|(_, refusal)| refusal)
                    .collect();
                owned_refusals.extend(protocol_refusals);
                if let protocol_obligation::Obligations::Refused(obligation_refusals) = obligations
                {
                    owned_refusals.extend(obligation_refusals);
                }
                protocol_check_refusals.push(ProtocolCheckRefusal {
                    declaration: protocol.name.name.clone(),
                    source_index: index,
                    declaration_span: protocol.name.span,
                    refusals: owned_refusals,
                });
            }
        }
        protocol_refused.push(protocol_places.last().is_some_and(Option::is_none));
        if cancel.tripped().is_some() {
            let mut cancelled = refusals;
            cancelled.extend(
                std::mem::take(protocol_check_refusals)
                    .into_iter()
                    .flat_map(|result| result.refusals),
            );
            let deferred = std::mem::take(&mut protocol_refinements)
                .into_iter()
                .flat_map(|(_, pending)| pending.into_refusals())
                .collect();
            return Err(with_deferred(cancelled, deferred));
        }
    }
    // A predicate join naming a protocol that was refused above is a
    // consequence of that refusal, not an ill-typed join target. Keep
    // both the missing-name reference locus and the target's original
    // typed refusal pair in the structured cause.
    let refused_protocol_causes: BTreeMap<String, _> = protocol_check_refusals
        .iter()
        .filter_map(|result| {
            let refusal = result.refusals.first()?;
            Some((
                result.declaration.clone(),
                (refusal.cause.code(), refusal.cause.cause()?),
            ))
        })
        .collect();
    for result in protocol_check_refusals.iter_mut() {
        for refusal in &mut result.refusals {
            let CheckCause::ProtocolAnchor(cause) = refusal.cause.as_ref() else {
                continue;
            };
            let ProtocolAnchorCause::JoinFunctionKind { function, span, .. } = cause.as_ref()
            else {
                continue;
            };
            let Some((code, dependency_cause)) =
                refused_protocol_causes.get(function.as_str()).copied()
            else {
                continue;
            };
            *refusal.cause =
                CheckCause::ProtocolAnchor(Edge::new(ProtocolAnchorCause::RefusedDependency {
                    function: function.clone(),
                    refused_dependency: Box::new(RefusedProtocolDependency {
                        declaration: function.clone(),
                        code,
                        cause: dependency_cause,
                    }),
                    consequence: true,
                    span: *span,
                }));
        }
    }
    // FR-147: the refinements whose abstract side is a protocol subject,
    // now that every protocol clause of the unit is checked (FR-136
    // "Order of the checks"). A clause refused by its own checks
    // reported its refusals; the refinement that names it reports none
    // for it and gives no `RefinementDraft`.
    {
        let protocol_views: Vec<refinement::ProtocolView<'_>> = self_protocols
            .iter()
            .map(|form| {
                let place = checked_protocols
                    .iter()
                    .position(|checked| checked.name == form.name.name.as_str());
                refinement::ProtocolView {
                    form,
                    checked: place
                        .and_then(|place| checked_protocols.get(place))
                        .filter(|_| !refused_protocols.contains(form.name.name.as_str())),
                    attempts: place
                        .and_then(|place| protocol_bindings.get(place))
                        .map_or(&[], Vec::as_slice),
                }
            })
            .collect();
        for (index, refinement) in self_refinements.iter().enumerate() {
            if is_protocol_subject(refinement) {
                check_one_refinement!(index, refinement, &protocol_views, false);
            }
        }
    }
    // FR-136 "Order of the checks": a refinement over a concrete protocol
    // has its rows resolved and its step classes covered now that the
    // clause is checked. A refused clause reports its own refusals
    // alone, and the refinement none beyond those it already found.
    let mut selected_protocols: Vec<Option<refinement::SelectedProtocol>> =
        std::iter::repeat_with(|| None)
            .take(refinement_slots.len())
            .collect();
    let protocol_views: Vec<refinement::ProtocolView<'_>> = self_protocols
        .iter()
        .map(|form| {
            let place = checked_protocols
                .iter()
                .position(|checked| checked.name == form.name.name.as_str());
            refinement::ProtocolView {
                form,
                checked: place
                    .and_then(|place| checked_protocols.get(place))
                    .filter(|_| !refused_protocols.contains(form.name.name.as_str())),
                attempts: place
                    .and_then(|place| protocol_bindings.get(place))
                    .map_or(&[], Vec::as_slice),
            }
        })
        .collect();
    for (slot, pending) in protocol_refinements {
        let index = pending.protocol();
        let place = protocol_places.get(index).copied().flatten();
        let clause = match (place, protocol_refused.get(index)) {
            (Some(place), Some(false)) => {
                match (
                    self_protocols.get(index),
                    checked_protocols.get(place),
                    protocol_bindings.get(place),
                ) {
                    (Some(form), Some(checked), Some(attempts)) => {
                        Some(refinement::ProtocolClause {
                            form,
                            checked,
                            attempts,
                        })
                    }
                    _ => None,
                }
            }
            _ => None,
        };
        let location = Location::root(Origin::Expression);
        let declarations = state_clause::ClauseDeclarations {
            unit: None,
            scope: &scope,
            signatures: &signatures,
            dispatch_tables: &dispatch_tables,
            models: &models,
            checking_limits: limits,
            location: &location,
            nodes_used,
            cancel: Some(cancel),
            staged: None,
            preconditions: &[],
        };
        let mut contract_cx = crate::family::CheckContext::new(
            &declarations,
            contract_limits,
            &mut contract_meter,
            &mut contract_diagnostics,
            &mut contract_scopes,
        );
        let (completed, used) = pending.complete(
            clause.as_ref(),
            &protocol_views,
            &declarations,
            &mut contract_cx,
        );
        nodes_used = used;
        match completed {
            Ok((checked, selected)) => {
                refinement_slots[slot] = Some(checked);
                selected_protocols[slot] = Some(selected);
            }
            Err(found) => refusals.extend(found),
        }
    }
    // FR-375: a model-abstract refinement whose rows select no protocol
    // was checked before any clause; its catalog takes the clauses over
    // its concrete model now.
    {
        let location = Location::root(Origin::Expression);
        let declarations = state_clause::ClauseDeclarations {
            unit: None,
            scope: &scope,
            signatures: &signatures,
            dispatch_tables: &dispatch_tables,
            models: &models,
            checking_limits: limits,
            location: &location,
            nodes_used,
            cancel: Some(cancel),
            staged: None,
            preconditions: &[],
        };
        for (checked, selected) in refinement_slots.iter_mut().zip(&selected_protocols) {
            let Some(checked) = checked.as_mut().filter(|_| selected.is_none()) else {
                continue;
            };
            if let Err(fault) = checked.catalog_concrete_protocols(&declarations, &protocol_views) {
                refusals.push(SemanticCheckRefusal {
                    location: location.clone(),
                    cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
                        fault,
                    )))),
                });
            }
        }
    }
    let (mut refinements, selected_protocols): (Vec<_>, Vec<_>) = refinement_slots
        .into_iter()
        .zip(selected_protocols)
        .filter_map(|(checked, selected)| Some((checked?, selected)))
        .unzip();
    let root_of = |selection: &DomainPackageRef| {
        model_selections
            .iter()
            .position(|held| held.identity == selection.identity)
            .and_then(|index| model_roots.get(index).cloned())
    };
    for checked in &mut refinements {
        checked.package_name = Some(package_name.clone());
        checked.abstract_model_version = model_versions
            .get(&checked.abstract_model_selection().identity)
            .cloned();
        checked.concrete_model_version = model_versions
            .get(&checked.concrete_model_selection().identity)
            .cloned();
        // FSpec FR-375: the refinement's subjects are the selected model
        // packages' `model_root` nodes, of the packages its own unit
        // selects (FR-480 "Selections and imports").
        checked.abstract_subject_node = root_of(checked.abstract_model_selection());
        checked.concrete_subject_node = root_of(checked.concrete_model_selection());
    }
    if !independent_protocols && !protocol_check_refusals.is_empty() {
        return Err(refusals);
    }
    checkin!(cx; continue_state_clause_refusals,contract_diagnostics,contract_limits,contract_meter,contract_scopes,dispatch_tables,function_kinds,independent_protocols,limits,model_roots,model_selections,model_versions,models,nodes_used,package_name,pending_types,protocol_check_refusals,protocol_profile,refusals,regions,scope,self_alias_names,self_clock_reading,self_native_names,self_profile_selections,self_protocol_attempts,self_protocols,self_refinement_internals,self_refinement_support,self_refinements,self_source_owners,self_state_graph_claims,self_temporal_clauses,self_terminals,signatures,state_clause_forms,typed_clauses,unit_refusals,access_views,checked_protocols,protocol_bindings,protocol_places,refinements,selected_protocols);
    Ok(())
}

/// The position of the protocol declaration that became the checked protocol
/// at `checked_index`, for the protocols whose own checks refused something
/// leave a gap in the checked list.
pub(super) fn original_protocol_index(
    protocol_places: &[Option<usize>],
    checked_index: usize,
) -> usize {
    protocol_places
        .iter()
        .position(|place| *place == Some(checked_index))
        .unwrap_or(checked_index)
}

#[implements("FSpec-FR-322-AC-481", "FSpec-FR-828-AC-3", "FSpec-FR-828-AC-10")]
pub(super) fn stage_temporal_and_claims(cx: &mut Cx<'_>) -> Result<(), Vec<SemanticCheckRefusal>> {
    let cancel = &cx.cancel.get().clone();
    checkout!(cx; checked_protocols,checked_task_sets,contract_diagnostics,contract_limits,contract_meter,contract_scopes,dispatch_tables,embedding,hybrid_bodies,limits,model_objects,models,nodes_used,object_types,package_name,pending_types,precondition_reads,refusals,scope,self_clock_reading,self_clock_units,self_dimension_equivalences,self_extension_forms,self_held_extensions,self_hybrid_claims,self_hybrids,self_hyper_clauses,self_nominal_spans,self_probabilistic,self_profile_selections,self_source_owners,self_state_graph_claims,self_synthesis_forms,self_task_set_forms,self_temporal_clauses,self_temporal_selections,self_time_sources,self_units,signatures,source,state_clause_names,task_sets_admitted);
    if !checked_protocols.is_empty() && !self_temporal_clauses.is_empty() {
        let invalid_identity_environment = || {
            vec![SemanticCheckRefusal {
                location: root(Origin::Expression),
                cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "step-identity",
                        "canonical-declarations-form-a-closed-environment",
                    ),
                )))),
            }]
        };
        scope = scope
            .with_step_identity_types(&package_name)
            .ok_or_else(invalid_identity_environment)?;
    }
    // FR-326: each `temporal` clause, checked through the `TemporalTrace`
    // family's contract under the unit's one temporal profile, then
    // FR-337: its `holds` conditions and `on each` guard typed over its
    // `over` parameter, now that every function signature is known.
    let time_units = time_units::TimeUnits::new(
        &self_units,
        &self_nominal_spans,
        &models,
        &self_dimension_equivalences,
        &source,
        &package_name,
    );
    let step_targets = step_read::StepReadTargets::of(&package_name, &checked_protocols, |name| {
        scope.protocol_named(name)
    });
    let temporal_declarations = temporal_clause::TemporalDeclarations {
        scope: &scope,
        selections: &self_temporal_selections,
        source: &source,
        package_name: &package_name,
        embedding: embedding.as_deref(),
        position_limit: limits.nodes(),
        models: &models,
        protocols: &checked_protocols,
        timed: temporal_clause::TimedContext {
            units: &time_units,
            time_sources: &self_time_sources,
            rational_bits: limits.rational_bits(),
            clock_units: &self_clock_units,
        },
    };
    let mut checked_temporal = Vec::with_capacity(self_temporal_clauses.len());
    for (index, clause) in self_temporal_clauses.iter().enumerate() {
        let mut contract_cx = crate::family::CheckContext::new(
            &temporal_declarations,
            contract_limits,
            &mut contract_meter,
            &mut contract_diagnostics,
            &mut contract_scopes,
        )
        .with_source_owner(self_source_owners.get(&clause.form.name.name).cloned());
        let outcome = temporal_clause::TemporalTraceFamily::check(clause, &mut contract_cx);
        // FR-337: the activation precedes the body in source, so a defect
        // of an `on each` guard refuses ahead of a refusal of the body.
        let body_refused = match &outcome {
            Err(StageFailure::Refused(refusal)) => {
                temporal_clause::refuses_after_activation(&clause.form, refusal)
            }
            Err(StageFailure::RefusedWithPayload(refusal, _)) => {
                temporal_clause::refuses_after_activation(&clause.form, refusal)
            }
            Ok(_) | Err(_) => false,
        };
        if body_refused {
            let location = lowering::temporal_location(index, lowering::TemporalSite::Claim);
            let condition_declarations = state_clause::ClauseDeclarations {
                unit: self_source_owners.get(&clause.form.name.name),
                scope: &scope,
                signatures: &signatures,
                dispatch_tables: &dispatch_tables,
                models: &models,
                checking_limits: limits,
                location: &location,
                nodes_used,
                cancel: Some(cancel),
                staged: None,
                preconditions: &[],
            };
            let mut condition_cx = crate::family::CheckContext::new(
                &condition_declarations,
                contract_limits,
                &mut contract_meter,
                &mut contract_diagnostics,
                &mut contract_scopes,
            );
            let guard = temporal_clause::condition::guard_refusal(
                index,
                &clause.form,
                &condition_declarations,
                &step_targets,
                &mut condition_cx.reborrow(&scope),
            );
            if !guard.is_empty() {
                refusals.extend(guard);
                if cancel.tripped().is_some() {
                    return Err(refusals);
                }
                continue;
            }
        }
        match outcome {
            Ok(staged) => {
                let checked = staged.into_value();
                let location = lowering::temporal_location(index, lowering::TemporalSite::Claim);
                let condition_declarations = state_clause::ClauseDeclarations {
                    unit: self_source_owners.get(&clause.form.name.name),
                    scope: &scope,
                    signatures: &signatures,
                    dispatch_tables: &dispatch_tables,
                    models: &models,
                    checking_limits: limits,
                    location: &location,
                    nodes_used,
                    cancel: Some(cancel),
                    staged: None,
                    preconditions: &[],
                };
                let mut condition_cx = crate::family::CheckContext::new(
                    &condition_declarations,
                    contract_limits,
                    &mut contract_meter,
                    &mut contract_diagnostics,
                    &mut contract_scopes,
                );
                match temporal_clause::condition::check_conditions(
                    index,
                    &clause.form,
                    &checked.0,
                    &condition_declarations,
                    &step_targets,
                    &mut condition_cx.reborrow(&scope),
                ) {
                    Ok((conditions, used)) => {
                        nodes_used = used;
                        checked_temporal.push((index, checked, conditions));
                    }
                    Err(failed) => {
                        refusals.extend(failed);
                        if cancel.tripped().is_some() {
                            return Err(refusals);
                        }
                    }
                }
            }
            Err(StageFailure::Limit(limit)) => {
                refusals.push(SemanticCheckRefusal {
                    location: root(Origin::Expression),
                    cause: Box::new(limit_cause(&limit)),
                });
                if cancel.tripped().is_some() {
                    return Err(refusals);
                }
            }
            Err(StageFailure::LimitWithPayload(limit, _)) => {
                refusals.push(SemanticCheckRefusal {
                    location: root(Origin::Expression),
                    cause: Box::new(limit_cause(&limit)),
                });
                if cancel.tripped().is_some() {
                    return Err(refusals);
                }
            }
            Err(StageFailure::Cancelled(_)) => return Err(refusals),
            Err(StageFailure::Fault(fault)) => {
                refusals.push(SemanticCheckRefusal {
                    location: root(Origin::Expression),
                    cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
                        fault,
                    )))),
                });
                return Err(refusals);
            }
            Err(StageFailure::Refused(refusal)) => refusals.push(refusal),
            Err(StageFailure::RefusedWithPayload(refusal, _)) => refusals.push(*refusal),
        }
    }
    // FR-185: the `random`, `reward` and `workload` declarations,
    // resolved, typed and recorded; FR-186: a `probabilistic` claim,
    // resolved, typed and recorded with its obligation identity.
    let task_set_owners: Vec<_> = (0..self_task_set_forms.len())
        .map(|index| {
            self_source_owners
                .get(&format!("task_set {index}"))
                .cloned()
        })
        .collect();
    let declaration_owners: Vec<_> = (0..self_probabilistic.len())
        .map(|index| {
            self_source_owners
                .get(&format!("probabilistic {index}"))
                .cloned()
        })
        .collect();
    let probabilistic_input = probabilistic::ProbabilisticInput {
        scope: &scope,
        signatures: &signatures,
        dispatch_tables: &dispatch_tables,
        models: &models,
        clock_reading: &self_clock_reading,
        model_objects: &model_objects,
        object_types: &object_types,
        time_sources: &self_time_sources,
        time_units: &time_units,
        preconditions: &precondition_reads,
        profiles: &self_profile_selections,
        limits,
        declaration_owners: &declaration_owners,
        task_set_owners: &task_set_owners,
        cancel,
    };
    let mut probabilistic_cx = crate::family::CheckContext::new(
        &scope,
        contract_limits,
        &mut contract_meter,
        &mut contract_diagnostics,
        &mut contract_scopes,
    );
    let checked_probabilistic = probabilistic::check(
        &self_probabilistic,
        &probabilistic_input,
        &mut probabilistic_cx,
        &mut nodes_used,
    );
    refusals.extend(checked_probabilistic.refusals);
    let probabilistic_formed_units = checked_probabilistic.formed_units;
    let probabilistic_model = checked_probabilistic.model;
    // FR-354: each declaration form of a selected extension, checked
    // against the typed-node schema entry of its production.
    let parser_context = fsl_forms::cst::ParserContext::new();
    let extension_input = extension::ExtensionInput {
        parser: &parser_context,
        scope: &scope,
        signatures: &signatures,
        held: &self_held_extensions,
        limits,
        cancel,
    };
    let checked_extensions = extension::check_forms(
        &self_extension_forms,
        &extension_input,
        &mut probabilistic_cx,
        &mut nodes_used,
    );
    refusals.extend(checked_extensions.refusals);
    let checked_extension_forms = checked_extensions.forms;
    // FSL FR-249: the `release` and `mode` switch declarations, resolved
    // against the task sets and the operations of the admitted models.
    if task_sets_admitted {
        let mut causes = task_set::check_releases(
            &self_task_set_forms,
            &probabilistic_input,
            &mut checked_task_sets,
        );
        causes.extend(task_set::check_mode_switches(
            &self_task_set_forms,
            &probabilistic_input,
            &mut checked_task_sets,
        ));
        refusals.extend(causes.into_iter().map(|cause| SemanticCheckRefusal {
            location: root(Origin::Expression),
            cause: Box::new(CheckCause::Temporal(Edge::new(cause))),
        }));
    }
    // FR-165: each state-graph claim, checked through the `StateGraph`
    // family's contract once every function signature is known, against
    // the same package-wide node total and contract meter.
    let mut checked_state_graph_claims = Vec::with_capacity(self_state_graph_claims.len());
    // FR-940 "Claim names": a claim name names one declaration of any
    // kind, so the later of two declarations that share a name, one of
    // them a state-graph claim, is refused at its name, naming both; the
    // later is the one that follows in source order.
    let mut named: Vec<(&str, fsl_foundation::Span, Option<usize>)> = Vec::new();
    named.extend(self_temporal_clauses.iter().map(|temporal| {
        (
            temporal.form.name.name.as_str(),
            temporal.form.name.span,
            None,
        )
    }));
    named.extend(
        state_clause_names
            .iter()
            .map(|(name, span)| (name.as_str(), *span, None)),
    );
    named.extend(
        self_probabilistic
            .iter()
            .filter_map(|declaration| match declaration {
                ProbabilisticDeclaration::Claim(claim) => {
                    Some((claim.name.name.as_str(), claim.name.span, None))
                }
                _ => None,
            }),
    );
    named.extend(
        self_state_graph_claims
            .iter()
            .enumerate()
            .map(|(position, claim)| {
                (
                    claim.form.name.name.as_str(),
                    claim.form.name.span,
                    Some(position),
                )
            }),
    );
    named.sort_by_key(|(_, span, _)| span.start);
    let mut collided = BTreeSet::new();
    for (index, (name, span, graph)) in named.iter().enumerate() {
        let earlier = named[..index].iter().find(|(earlier, _, earlier_graph)| {
            earlier == name && (graph.is_some() || earlier_graph.is_some())
        });
        if let Some((_, earlier_span, _)) = earlier {
            refusals.push(SemanticCheckRefusal {
                location: root(Origin::Expression),
                cause: Box::new(CheckCause::StateGraph(Edge::new(
                    StateGraphCause::AmbiguousName {
                        name: (*name).to_owned(),
                        earlier: *earlier_span,
                        span: *span,
                    },
                ))),
            });
            if let Some(position) = graph {
                collided.insert(*position);
            }
        }
    }
    for (position, claim) in self_state_graph_claims.iter().enumerate() {
        let location = root(Origin::Expression);
        if collided.contains(&position) {
            continue;
        }
        let declarations = state_clause::ClauseDeclarations {
            unit: self_source_owners.get(&claim.form.name.name),
            scope: &scope,
            signatures: &signatures,
            dispatch_tables: &dispatch_tables,
            models: &models,
            checking_limits: limits,
            location: &location,
            nodes_used,
            cancel: Some(cancel),
            staged: pending_types.as_ref(),
            preconditions: &[],
        };
        let mut contract_cx = crate::family::CheckContext::new(
            &declarations,
            contract_limits,
            &mut contract_meter,
            &mut contract_diagnostics,
            &mut contract_scopes,
        )
        .with_source_owner(self_source_owners.get(&claim.form.name.name).cloned());
        match state_graph_claim::StateGraphFamily::check(claim, &mut contract_cx) {
            Ok(staged) => {
                let checked = staged.into_value();
                nodes_used = checked.nodes_used;
                checked_state_graph_claims.push(checked);
            }
            Err(StageFailure::Limit(limit)) => {
                refusals.push(SemanticCheckRefusal {
                    location,
                    cause: Box::new(limit_cause(&limit)),
                });
                if cancel.tripped().is_some() {
                    return Err(refusals);
                }
            }
            Err(StageFailure::LimitWithPayload(limit, _)) => {
                refusals.push(SemanticCheckRefusal {
                    location: location.clone(),
                    cause: Box::new(limit_cause(&limit)),
                });
                if cancel.tripped().is_some() {
                    return Err(refusals);
                }
            }
            Err(StageFailure::Cancelled(_)) => return Err(refusals),
            Err(StageFailure::Fault(fault)) => {
                refusals.push(SemanticCheckRefusal {
                    location: location.clone(),
                    cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
                        fault,
                    )))),
                });
                return Err(refusals);
            }
            Err(StageFailure::Refused(refusal)) => {
                let exhausted = matches!(refusal.cause.as_ref(), CheckCause::ResourceExhausted(_));
                refusals.push(refusal);
                if exhausted {
                    return Err(refusals);
                }
            }
            Err(StageFailure::RefusedWithPayload(refusal, _)) => {
                let exhausted = matches!(refusal.cause.as_ref(), CheckCause::ResourceExhausted(_));
                refusals.push(*refusal);
                if exhausted {
                    return Err(refusals);
                }
            }
        }
    }
    // FR-447: each `hybrid` declaration and each claim over one, checked
    // against the same package-wide node total.
    let hybrid_callees = hybrid::Callees {
        signatures: &signatures,
        bodies: &hybrid_bodies,
    };
    let checked_hybrid = hybrid::check_models(
        &self_hybrids,
        &hybrid_callees,
        limits.nodes(),
        &mut nodes_used,
    );
    let checked_hybrid_claims = hybrid::check_claims(
        &self_hybrid_claims,
        &hybrid::ClaimInputs {
            models: &checked_hybrid.models,
            index: &checked_hybrid.index,
            scope: &scope,
            units: &time_units,
            rational_bits: limits.rational_bits(),
            callees: &hybrid_callees,
            node_limit: limits.nodes(),
        },
        &mut nodes_used,
    );
    let hybrid_exhausted = checked_hybrid
        .refusals
        .iter()
        .chain(&checked_hybrid_claims.refusals)
        .any(|refusal| matches!(refusal.cause.as_ref(), CheckCause::ResourceExhausted(_)));
    refusals.extend(checked_hybrid.refusals);
    refusals.extend(checked_hybrid_claims.refusals);
    if hybrid_exhausted {
        return Err(refusals);
    }
    let checked_hybrid_syntheses = hybrid_synthesis::check_forms(
        &self_synthesis_forms,
        &hybrid_synthesis::SynthesisInputs {
            declarations: &self_hybrids,
            models: &checked_hybrid.models,
            index: &checked_hybrid.index,
            scope: &scope,
            source_owners: &self_source_owners,
            node_limit: limits.nodes(),
        },
        &mut nodes_used,
    )?;
    let checked_hybrid_models = checked_hybrid.models;
    let checked_hybrid_claim_list = checked_hybrid_claims.claims;
    // FR-172: each `hyper` clause and `relation`, checked through the
    // `TemporalTrace` family under the unit's one temporal profile. A
    // clause that checks is refused as not emitted, as a `temporal`
    // clause is.
    let hyper_declarations = hyper_clause::HyperDeclarations {
        temporal: temporal_clause::TemporalDeclarations {
            scope: &scope,
            selections: &self_temporal_selections,
            source: &source,
            package_name: &package_name,
            embedding: embedding.as_deref(),
            position_limit: limits.nodes(),
            models: &models,
            protocols: &checked_protocols,
            timed: temporal_clause::TimedContext {
                units: &time_units,
                time_sources: &self_time_sources,
                rational_bits: limits.rational_bits(),
                clock_units: &self_clock_units,
            },
        },
        models: &models,
        signatures: &signatures,
        dispatch_tables: &dispatch_tables,
        checking_limits: limits,
        cancel: Some(cancel),
        nodes_used: std::cell::Cell::new(nodes_used),
        behaviours_checked: std::cell::Cell::new(0),
        clause_source: std::cell::RefCell::new(None),
    };
    let mut checked_hyper: Vec<hyper_clause::HyperClauseDraft> = Vec::new();
    let mut checked_finite_hyper: Vec<hyper_clause::CheckedFiniteHyperClause> = Vec::new();
    let mut checked_relations: Vec<hyper_clause::RelationDraft> = Vec::new();
    for clause in &self_hyper_clauses {
        let mut contract_cx = crate::family::CheckContext::new(
            &hyper_declarations,
            contract_limits,
            &mut contract_meter,
            &mut contract_diagnostics,
            &mut contract_scopes,
        )
        .with_source_owner(self_source_owners.get(clause.name()).cloned());
        match hyper_clause::HyperTraceFamily::check(clause, &mut contract_cx) {
            Ok(staged) => match staged.into_value() {
                // FR-488: a clause over `behaviours` is emitted unless
                // it is one of the constructs S4 refuses.
                hyper_clause::HyperChecked::Behaviours(checked) => {
                    match hyper_clause::emission::unemitted(&checked, &models, &scope) {
                        Some(refusal) => refusals.push(refusal),
                        None => checked_hyper.push(*checked),
                    }
                }
                hyper_clause::HyperChecked::Finite(checked) => {
                    checked_finite_hyper.push(*checked);
                }
                hyper_clause::HyperChecked::Relation(relation) => {
                    checked_relations.push(*relation);
                }
            },
            Err(StageFailure::Limit(limit)) => {
                refusals.push(SemanticCheckRefusal {
                    location: root(Origin::Expression),
                    cause: Box::new(limit_cause(&limit)),
                });
                if cancel.tripped().is_some() {
                    return Err(refusals);
                }
            }
            Err(StageFailure::LimitWithPayload(limit, _)) => {
                refusals.push(SemanticCheckRefusal {
                    location: root(Origin::Expression),
                    cause: Box::new(limit_cause(&limit)),
                });
                if cancel.tripped().is_some() {
                    return Err(refusals);
                }
            }
            Err(StageFailure::Cancelled(_)) => return Err(refusals),
            Err(StageFailure::Fault(fault)) => {
                refusals.push(SemanticCheckRefusal {
                    location: root(Origin::Expression),
                    cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
                        fault,
                    )))),
                });
                return Err(refusals);
            }
            Err(StageFailure::Refused(refusal)) => refusals.push(refusal),
            Err(StageFailure::RefusedWithPayload(refusal, _)) => refusals.push(*refusal),
        }
    }
    // The nodes the hyper conditions checked count against the package's
    // ceiling beside every other declaration's.
    nodes_used = hyper_declarations.nodes_used.get();
    if !refusals.is_empty() {
        return Err(refusals);
    }
    // Static definedness is checked per declaration now, inside
    // `family::check_declaration_body`, immediately after that same
    // declaration's typing -- `calls` (one entry per admitted function,
    // in the same order as `functions`) is collected there, not by a
    // separate pass over `&functions` here. Termination is unchanged: it
    // is still a whole-package call-graph analysis over every
    // declaration's own `calls` at once (see `check_declaration_body`'s
    // own doc for why it cannot move alongside typing/definedness).
    checkin!(cx; checked_protocols,checked_task_sets,contract_diagnostics,contract_limits,contract_meter,contract_scopes,dispatch_tables,embedding,hybrid_bodies,limits,model_objects,models,nodes_used,object_types,package_name,pending_types,precondition_reads,refusals,scope,self_clock_reading,self_clock_units,self_dimension_equivalences,self_extension_forms,self_held_extensions,self_hybrid_claims,self_hybrids,self_hyper_clauses,self_nominal_spans,self_probabilistic,self_profile_selections,self_source_owners,self_state_graph_claims,self_synthesis_forms,self_task_set_forms,self_temporal_clauses,self_temporal_selections,self_time_sources,self_units,signatures,source,state_clause_names,task_sets_admitted,checked_extension_forms,checked_finite_hyper,checked_hybrid_claim_list,checked_hybrid_models,checked_hybrid_syntheses,checked_hyper,checked_relations,checked_state_graph_claims,checked_temporal,probabilistic_formed_units,probabilistic_model,time_units);
    Ok(())
}

pub(super) fn stage_lowering_inputs(cx: &mut Cx<'_>) -> Result<(), Vec<SemanticCheckRefusal>> {
    checkout!(cx; checked_finite_hyper,checked_hyper,checked_protocols,checked_state_graph_claims,checked_temporal,drafts,probabilistic_formed_units,protocol_places,scope,typed_clauses);
    let members: Vec<termination::TerminationSubject<'_>> = drafts
        .iter()
        .map(|(signature, body, _)| termination::TerminationSubject {
            name: &signature.name,
            parameters: &signature.parameters,
            measure: body
                .measure
                .as_ref()
                .map(filament_checked::CheckedBody::root),
            calls: &body.calls,
        })
        .collect();
    let mut refusals = termination::check(&members);
    if !refusals.is_empty() {
        return Err(refusals);
    }
    // FR-092/FR-093: lower every function to FR-322 nodes
    // and key them, each callee before its callers, and record every
    // node's source occurrences (FR-062-AC-2/FR-065-AC-3's
    // occurrence-keyed source map). A function's identity is its
    // function node's key; a call's is its `expression` node's key.
    let locations: Vec<Location> = drafts
        .iter()
        .enumerate()
        .map(|(index, (signature, _, _))| body_location(index, &signature.name))
        .collect();
    // What each function's key hashes besides its own body: the
    // functions it calls and the protocols it refers to.
    let function_edges: Vec<(Vec<usize>, Vec<usize>)> = drafts
        .iter()
        .map(|(_, body, _)| {
            let mut callees = body.body.root().callees();
            let mut protocols = body.body.root().protocol_references();
            if let Some(measure) = &body.measure {
                callees.extend(measure.root().callees());
                protocols.extend(measure.root().protocol_references());
            }
            let protocols = protocols
                .into_iter()
                .filter_map(|source| protocol_places.get(source).copied().flatten())
                .collect();
            (callees, protocols)
        })
        .collect();
    let occurrences = family::OccurrenceMap::default();
    // FR-094: the package's units and every compound unit typing formed,
    // kept until lowering has keyed each one's type node.
    let mut units = scope.types().units().clone();
    units.append(probabilistic_formed_units);
    for (_, body, _) in &drafts {
        units.append(body.formed_units.clone());
    }
    for clause in &mut typed_clauses {
        units.append(std::mem::take(&mut clause.formed_units));
    }
    for (_, _, conditions) in &mut checked_temporal {
        for condition in conditions.all_mut() {
            units.append(std::mem::take(&mut condition.formed_units));
        }
    }
    for clause in &mut checked_hyper {
        for table in clause.take_formed_units() {
            units.append(table);
        }
    }
    for clause in &mut checked_finite_hyper {
        units.append(clause.take_formed_units());
    }
    for claim in &mut checked_state_graph_claims {
        for table in claim.take_formed_units() {
            units.append(table);
        }
    }
    for protocol in &mut checked_protocols {
        units.append(std::mem::take(&mut protocol.obligation_units));
        units.append(std::mem::take(&mut protocol.slots.formed_units));
    }
    let evaluation_units = match super::identify_formed_units(&units) {
        Ok(formed) => formed,
        Err(identity) => {
            refusals.push(SemanticCheckRefusal {
                location: root(Origin::Expression),
                cause: Box::new(CheckCause::Identity(identity)),
            });
            FormedUnits::default()
        }
    };
    let function_formed: Vec<FormedUnits> = drafts
        .iter()
        .zip(&locations)
        .map(
            |((_, body, _), location)| match super::identify_formed_units(&body.formed_units) {
                Ok(formed) => formed,
                Err(identity) => {
                    refusals.push(SemanticCheckRefusal {
                        location: location.clone(),
                        cause: Box::new(CheckCause::Identity(identity)),
                    });
                    FormedUnits::default()
                }
            },
        )
        .collect();
    checkin!(cx; checked_finite_hyper,checked_hyper,checked_protocols,checked_state_graph_claims,checked_temporal,drafts,protocol_places,scope,typed_clauses,refusals,evaluation_units,function_edges,function_formed,locations,occurrences,units);
    Ok(())
}

pub(super) fn stage_lower_in_order(
    cx: &mut Cx<'_>,
    lowering: &mut lowering::Lowering<'_>,
    models: &[AdmittedModel],
) -> Result<(), Vec<SemanticCheckRefusal>> {
    checkout!(cx; checked_protocols,checked_temporal,drafts,function_edges,function_parameter_spans,locations,model_clauses,population_targets,protocol_check_refusals,protocol_places,refusals,result_population_targets,self_emit_unwritten_protocols,self_protocols,signatures,site_spans,type_spans);
    // Relationship declarations are model graph roots. No existing
    // checked value type names one, so root them before lowering the
    // unit's functions; otherwise the relation family disappears from
    // the package even though the selected model declares it.
    let relationship_locations: BTreeMap<String, Location> = models
        .iter()
        .filter_map(|model| {
            let alias = model.alias()?.to_owned();
            Some((alias.clone(), root(Origin::TypeDeclaration { name: alias })))
        })
        .collect();
    if let Err(refusal) = lowering.relationship_nodes(&relationship_locations) {
        refusals.push(refusal);
    }
    // Native selected-document projection needs object declarations even
    // when only an unused population or another model member names them.
    if let Err(refusal) = lowering.selected_object_nodes(&relationship_locations) {
        refusals.push(refusal);
    }
    if let Err(refusal) = lowering.selected_enum_nodes(&relationship_locations) {
        refusals.push(refusal);
    }
    // FR-092/FR-093: the functions and the protocols are lowered in
    // dependency order, each node's callees and referenced protocols
    // keyed before it.
    for (protocol, place) in self_protocols.iter().zip(&protocol_places) {
        let Some(checked) = place.and_then(|place| checked_protocols.get(place)) else {
            continue;
        };
        register_protocol_sites(protocol, checked, &mut type_spans, &mut site_spans);
    }
    let protocol_inputs =
        match protocol_reference::inputs(&self_protocols, &protocol_places, &checked_protocols) {
            Ok(inputs) => Some(inputs),
            Err(refusal) => {
                refusals.push(refusal);
                None
            }
        };
    let protocol_list: &[lowering::ProtocolInput<'_>] = protocol_inputs.as_deref().unwrap_or(&[]);
    lowering.begin_protocols(
        self_protocols
            .iter()
            .map(|protocol| protocol.name.name.clone())
            .collect(),
    );
    let temporal_positions: BTreeMap<usize, usize> = checked_temporal
        .iter()
        .enumerate()
        .map(|(dense, (source, _, _))| (*source, dense))
        .collect();
    let mut protocol_edges: Vec<(Vec<usize>, Vec<usize>, Vec<usize>)> = protocol_list
        .iter()
        .map(|protocol| {
            let (functions, source_protocols, required) = protocol.dependencies();
            let protocols = source_protocols
                .into_iter()
                .filter_map(|source| protocol_places.get(source).copied().flatten())
                .collect();
            let required = required
                .iter()
                .filter_map(|source| temporal_positions.get(source).copied())
                .collect();
            (functions, protocols, required)
        })
        .collect();
    // A predicate join is a checked function reference even though the
    // function's public node key is attached after lowering. Include its
    // declaration edge now so protocol/function cycles enter the same
    // SCC before either side is keyed.
    for (protocol_index, protocol) in protocol_list.iter().enumerate() {
        for pending in &protocol.checked.pending_predicate_joins {
            if let Some(function) = signatures.position(&pending.name) {
                protocol_edges[protocol_index].0.push(function);
            }
        }
        protocol_edges[protocol_index].0.sort_unstable();
        protocol_edges[protocol_index].0.dedup();
    }
    let temporal_edges: Vec<(Vec<usize>, Vec<usize>)> = checked_temporal
        .iter()
        .map(|(_, checked, conditions)| {
            let mut functions = Vec::new();
            let mut protocols = Vec::new();
            for condition in conditions.all() {
                let root = condition.body.root();
                functions.extend(root.callees());
                protocols.extend(
                    root.protocol_references()
                        .into_iter()
                        .filter_map(|source| protocol_places.get(source).copied().flatten()),
                );
            }
            for fairness in checked.0.protocol_fairness() {
                if let Some(index) = protocol_list
                    .iter()
                    .position(|protocol| protocol.form.name.name == fairness.protocol())
                {
                    protocols.push(index);
                }
            }
            functions.sort_unstable();
            functions.dedup();
            protocols.sort_unstable();
            protocols.dedup();
            (functions, protocols)
        })
        .collect();
    let deferred_protocol_fairness: BTreeSet<usize> = checked_temporal
        .iter()
        .enumerate()
        .filter_map(|(dense, (source, checked, conditions))| {
            // FSpec FR-828: a clause that reads a step of a protocol with
            // attempts lowers after the protocol's nodes are settled.
            let reads_attempts = conditions.all().any(|condition| {
                condition
                    .body
                    .root()
                    .step_read_protocols()
                    .into_iter()
                    .any(|read| {
                        protocol_places
                            .get(read)
                            .copied()
                            .flatten()
                            .and_then(|place| protocol_list.get(place))
                            .is_some_and(|protocol| {
                                protocol
                                    .checked
                                    .controls
                                    .controls()
                                    .iter()
                                    .any(|control| control.step() == filament_checked::model::protocol::ControlStep::Attempt)
                                    || !protocol.checked.obligations.compensations().is_empty()
                            })
                    })
            });
            if reads_attempts {
                return Some(dense);
            }
            checked
                .0
                .protocol_fairness()
                .iter()
                .any(|fairness| {
                    protocol_list
                        .iter()
                        .find(|protocol| protocol.form.name.name == fairness.protocol())
                        .is_some_and(|protocol| {
                            protocol
                                .checked
                                .controls
                                .controls()
                                .iter()
                                .any(|control| control.step() == filament_checked::model::protocol::ControlStep::Attempt)
                                || !protocol.checked.obligations.compensations().is_empty()
                                // QSL-4214: the protocol lists this clause in
                                // `requires temporal`, so its clause waits for
                                // the nodes the targets name.
                                || protocol
                                    .checked
                                    .requirements
                                    .iter()
                                    .any(|requirement| requirement.temporal() == *source)
                        })
                })
                .then_some(dense)
        })
        .collect();
    lowering.defer_protocols_for_fairness(
        protocol_list
            .iter()
            .filter(|protocol| {
                protocol.checked.requirements.iter().any(|requirement| {
                    temporal_positions
                        .get(&requirement.temporal())
                        .is_some_and(|dense| deferred_protocol_fairness.contains(dense))
                })
            })
            .map(|protocol| protocol.source_index)
            .collect(),
    );
    let order = lowering::dependency_order(&function_edges, &protocol_edges, &temporal_edges);
    let mut lower_protocol = |lowering: &mut lowering::Lowering<'_>,
                              _refusals: &mut Vec<SemanticCheckRefusal>,
                              index: usize,
                              cyclic: bool| {
        let Some(protocol) = protocol_list.get(index) else {
            return;
        };
        match lowering.protocol_node_step(protocol.source_index, protocol, cyclic) {
            // The refusal of a protocol with an unwritten construct is
            // this check's emission gate, as the refinement's is.
            Ok(unsupported) => {
                if !self_emit_unwritten_protocols && !unsupported.is_empty() {
                    protocol_check_refusals.push(ProtocolCheckRefusal {
                        declaration: protocol.form.name.name.clone(),
                        source_index: protocol.source_index,
                        declaration_span: protocol.form.name.span,
                        refusals: unsupported,
                    });
                }
            }
            Err(refusal) => protocol_check_refusals.push(ProtocolCheckRefusal {
                declaration: protocol.form.name.name.clone(),
                source_index: protocol.source_index,
                declaration_span: protocol.form.name.span,
                refusals: vec![refusal],
            }),
        }
    };
    let lower_functions = |lowering: &mut lowering::Lowering<'_>,
                           refusals: &mut Vec<SemanticCheckRefusal>,
                           group: &lowering::FunctionGroup,
                           in_cycle: bool| {
        let inputs: Vec<lowering::FunctionInput<'_>> = group
            .members
            .iter()
            .filter_map(|&index| {
                let (signature, body, kind) = drafts.get(index)?;
                Some(lowering::FunctionInput {
                    name: &signature.name,
                    kind: *kind,
                    location: &locations[index],
                    parameters: &signature.parameters,
                    parameter_spans: function_parameter_spans
                        .get(index)
                        .and_then(|spans| spans.as_deref()),
                    result: &signature.result,
                    body: body.body.root(),
                    body_slots: &body.slot_names,
                    measure: body
                        .measure
                        .as_ref()
                        .map(filament_checked::CheckedBody::root),
                    measure_slots: &body.measure_slot_names,
                    population_targets: population_targets
                        .get(index)
                        .map(Vec::as_slice)
                        .unwrap_or_default(),
                    result_population_target: result_population_targets
                        .get(index)
                        .cloned()
                        .flatten(),
                    clause: model_clauses.get(&index),
                })
            })
            .collect();
        if in_cycle {
            refusals.extend(lowering.function_group_in_cycle(group, &inputs));
        } else {
            refusals.extend(lowering.function_group(group, &inputs));
        }
    };
    let mut lowered_temporal: Vec<Option<lowering::LoweredTemporalClause>> =
        std::iter::repeat_with(|| None)
            .take(checked_temporal.len())
            .collect();
    for step in &order {
        match step {
            lowering::LoweringStep::Functions(group) => {
                lower_functions(lowering, &mut refusals, group, false);
            }
            lowering::LoweringStep::Protocol(index) => {
                lower_protocol(lowering, &mut refusals, *index, false);
            }
            lowering::LoweringStep::Temporal(index) => {
                if !deferred_protocol_fairness.contains(index) {
                    lower_temporal(
                        lowering,
                        &mut refusals,
                        &checked_temporal,
                        *index,
                        &mut lowered_temporal,
                    );
                }
            }
            lowering::LoweringStep::Cycle {
                protocols,
                functions,
                temporals,
            } => {
                let function_indices: Vec<usize> = functions
                    .iter()
                    .flat_map(|group| group.members.iter().copied())
                    .collect();
                let source_protocols: Vec<usize> = protocols
                    .iter()
                    .filter_map(|index| protocol_list.get(*index))
                    .map(|protocol| protocol.source_index)
                    .collect();
                lowering.begin_mixed_cycle(&source_protocols, &function_indices);
                for index in protocols {
                    lower_protocol(lowering, &mut refusals, *index, true);
                }
                for group in functions {
                    lower_functions(lowering, &mut refusals, group, true);
                }
                let defer_attempt_clause = protocols.iter().any(|index| {
                    protocol_list.get(*index).is_some_and(|protocol| {
                        protocol.checked.controls.controls().iter().any(|control| {
                            control.step()
                                == filament_checked::model::protocol::ControlStep::Attempt
                        })
                    })
                });
                if let Err(refusal) = lowering.settle_mixed_cycle(defer_attempt_clause) {
                    refusals.push(refusal);
                }
                for index in temporals {
                    if !deferred_protocol_fairness.contains(index) {
                        lower_temporal(
                            lowering,
                            &mut refusals,
                            &checked_temporal,
                            *index,
                            &mut lowered_temporal,
                        );
                    }
                }
            }
        }
    }
    checkin!(cx; checked_protocols,checked_temporal,drafts,function_edges,function_parameter_spans,locations,model_clauses,population_targets,protocol_check_refusals,protocol_places,refusals,result_population_targets,self_emit_unwritten_protocols,self_protocols,signatures,site_spans,type_spans,deferred_protocol_fairness,lowered_temporal,temporal_positions);
    Ok(())
}

/// Lower the temporal clause at dense position `dense`, recording its node key
/// or its refusal.
pub(super) fn lower_temporal(
    lowering: &mut lowering::Lowering<'_>,
    refusals: &mut Vec<SemanticCheckRefusal>,
    checked_temporal: &[(
        usize,
        temporal_clause::ClauseCheck,
        temporal_clause::condition::TypedConditions,
    )],
    dense: usize,
    lowered_temporal: &mut [Option<lowering::LoweredTemporalClause>],
) {
    let Some((index, checked, conditions)) = checked_temporal.get(dense) else {
        return;
    };
    match lowering.temporal_clause(&lowering::TemporalClauseInput {
        index: *index,
        clause: &checked.0,
        facts: &checked.1,
        conditions,
    }) {
        Ok(lowered) => {
            lowering.record_temporal_key(*index, lowered.key.clone());
            if let Some(slot) = lowered_temporal.get_mut(dense) {
                *slot = Some(lowered);
            }
        }
        Err(refusal) => {
            lowering.record_temporal_refused(*index);
            refusals.push(refusal);
        }
    }
}

pub(super) fn stage_lower_clauses_and_attempts(
    cx: &mut Cx<'_>,
    lowering: &mut lowering::Lowering<'_>,
    scope: &Scope,
    models: &[AdmittedModel],
) -> Result<(), Vec<SemanticCheckRefusal>> {
    let cancel = &cx.cancel.get().clone();
    let mut hooked: BTreeSet<usize> = BTreeSet::new();
    checkout!(cx; checked_hyper,checked_protocols,checked_relations,checked_temporal,deferred_protocol_fairness,lowered_temporal,temporal_positions,protocol_bindings,protocol_places,refinements,refusals,selected_protocols,self_emit_unwritten_protocols,self_protocols,self_time_sources,state_clause_forms,timed_models,typed_clauses);
    // FR-104 "Requirements" (SR-736 FND-008): mint every named
    // operation's frame occurrence up front, in ascending (declaring,
    // name) order, before any clause is lowered, so its ordinal never
    // depends on which clause names it first. FR-105 (SR-751 round 2):
    // each anchor still carries a real clause location (never
    // `generated_location`), because `frame`/`operation_anchor` name no
    // position of their own -- the operation is declared in the domain
    // package, not the unit.
    let clause_locations: Vec<Location> = state_clause_forms
        .iter()
        .enumerate()
        .map(|(index, form)| clause_location(index, &form.name))
        .collect();
    let clause_name_locations: Vec<Location> = (0..state_clause_forms.len())
        .map(lowering::state_clause_name_location)
        .collect();
    // FR-105 "Outputs": each clause's qualified operation reference, where
    // the frame's `generated` occurrence is placed if the clause is the
    // first to name the operation.
    let reference_locations: Vec<Location> = (0..state_clause_forms.len())
        .map(lowering::state_operation_location)
        .collect();
    // FR-114: every protocol attempt's own real location
    // (never `generated_location`), the same reason a clause's own
    // `AnchorInput::location` must be real (FR-096).
    let attempt_locations: Vec<Vec<Location>> = protocol_bindings
        .iter()
        .enumerate()
        .map(|(protocol_index, bindings)| {
            let source_protocol_index = original_protocol_index(&protocol_places, protocol_index);
            (0..bindings.len())
                .map(|attempt_index| {
                    root(Origin::ProtocolAttempt {
                        protocol: source_protocol_index,
                        attempt: attempt_index,
                    })
                })
                .collect()
        })
        .collect();
    let attempt_reference_locations: Vec<Vec<Location>> = protocol_bindings
        .iter()
        .enumerate()
        .map(|(protocol_index, bindings)| {
            let source_protocol_index = original_protocol_index(&protocol_places, protocol_index);
            (0..bindings.len())
                .map(|attempt_index| {
                    lowering::protocol_attempt_operation_location(
                        source_protocol_index,
                        attempt_index,
                    )
                })
                .collect()
        })
        .collect();
    // FR-381: each `compensate` template's own location, under which its
    // operation is lowered to the same shared anchor and frame nodes an
    // attempt naming the operation is (index-aligned with each checked
    // protocol's `obligations.compensations`).
    let template_locations: Vec<Vec<Location>> = checked_protocols
        .iter()
        .map(|checked| {
            checked
                .obligations
                .compensations()
                .iter()
                .map(|template| {
                    root(Origin::TypeDeclaration {
                        name: lowering::compensation_origin(&checked.name, &template.name()),
                    })
                })
                .collect()
        })
        .collect();
    // FR-105-AC-11: a frame occurrence uses the first operation-naming
    // clause or protocol attempt in source order. The declaration span
    // start orders candidates; the reference location itself resolves to
    // the qualified operation name in that declaration.
    // FR-488: each `align skip` operation of a hyper clause, resolved to
    // its declaring type and operation, anchored like a clause's.
    let hyper_skipped: Vec<(
        usize,
        usize,
        filament_exact::EffectiveId,
        filament_checked::model::operation::OperationDeclaration,
        Location,
    )> = checked_hyper
        .iter()
        .enumerate()
        .flat_map(|(clause_index, clause)| {
            clause
                .align_skip()
                .iter()
                .enumerate()
                .filter_map({
                    let models = &models;
                    let scope = &scope;
                    move |(skip_index, key)| {
                        let declaring = models
                            .iter()
                            .find_map(|model| model.effective_id(&key.declaring))?;
                        let operation = scope
                            .operation_declaration(declaring.clone(), key.operation.as_str())?
                            .clone();
                        Some((
                            clause_index,
                            clause.span().start,
                            declaring,
                            operation,
                            hyper_clause::lowering::hyper_location(
                                clause_index,
                                hyper_clause::lowering::Site::AlignSkip(skip_index),
                            ),
                        ))
                    }
                })
                .collect::<Vec<_>>()
        })
        .collect();
    let relation_operations: Vec<
        Vec<(
            filament_exact::EffectiveId,
            filament_checked::model::operation::OperationDeclaration,
            Location,
        )>,
    > = checked_relations
        .iter()
        .enumerate()
        .map(|(relation_index, relation)| {
            relation
                .executions
                .iter()
                .zip(relation.execution_aliases())
                .enumerate()
                .filter_map(|(execution_index, (execution, alias))| {
                    let operation = execution.operation();
                    let model =
                        scope.declared_model(models, relation.name.as_str(), alias.as_str())?;
                    let declaring = model.effective_id(&operation.declaring)?;
                    let declaration = scope
                        .operation_declaration(declaring.clone(), operation.operation.as_str())?
                        .clone();
                    Some((
                        declaring,
                        declaration,
                        hyper_clause::lowering::hyper_location(
                            relation_index,
                            hyper_clause::lowering::Site::RelationExecution(
                                relation_index,
                                execution_index,
                            ),
                        ),
                    ))
                })
                .collect()
        })
        .collect();
    let mut source_ordered_anchors: Vec<(usize, lowering::AnchorInput<'_>)> = state_clause_forms
        .iter()
        .zip(clause_locations.iter().zip(&reference_locations))
        .filter_map(|(form, (location, reference))| {
            form.operation.as_ref().map(|operation| {
                (
                    form.spans.declaration.start,
                    lowering::AnchorInput {
                        declaring: operation.declaring().clone(),
                        operation: &operation.declaration(),
                        location,
                        reference,
                    },
                )
            })
        })
        .collect();
    for (protocol_index, ((bindings, locations), references)) in protocol_bindings
        .iter()
        .zip(&attempt_locations)
        .zip(&attempt_reference_locations)
        .enumerate()
    {
        let source_protocol_index = original_protocol_index(&protocol_places, protocol_index);
        for ((bound, location), reference) in bindings.iter().zip(locations).zip(references) {
            let source_order = self_protocols
                .get(source_protocol_index)
                .and_then(|protocol| protocol.declarations.get(bound.declaration))
                .map_or(usize::MAX, |declaration| declaration.name.span.start);
            source_ordered_anchors.push((
                source_order,
                lowering::AnchorInput {
                    declaring: bound.operation.declaring().clone(),
                    operation: &bound.operation.declaration(),
                    location,
                    reference,
                },
            ));
        }
    }
    for (_, source_order, declaring, operation, location) in &hyper_skipped {
        source_ordered_anchors.push((
            *source_order,
            lowering::AnchorInput {
                declaring: declaring.clone(),
                operation,
                location,
                reference: location,
            },
        ));
    }
    for (relation_index, executions) in relation_operations.iter().enumerate() {
        for (declaring, operation, location) in executions {
            source_ordered_anchors.push((
                checked_relations[relation_index].span().start,
                lowering::AnchorInput {
                    declaring: declaring.clone(),
                    operation,
                    location,
                    reference: location,
                },
            ));
        }
    }
    source_ordered_anchors.sort_by_key(|(source_order, _)| *source_order);
    let mut anchors: Vec<lowering::AnchorInput<'_>> = source_ordered_anchors
        .into_iter()
        .map(|(_, anchor)| anchor)
        .collect();
    for (checked, locations) in checked_protocols.iter().zip(&template_locations) {
        for (template, location) in checked.obligations.compensations().iter().zip(locations) {
            anchors.push(lowering::AnchorInput {
                declaring: template.operation().declaring().clone(),
                operation: &template.operation().declaration(),
                location,
                reference: location,
            });
        }
    }
    // FR-230-AC-35: resolve each admitted tick operation to the same
    // declaration and operation-anchor machinery used by clauses and
    // protocol attempts. Keep the input owned here so the anchor joins
    // the canonical frame-registration order above.
    let timed_operations: Vec<(
        usize,
        filament_exact::EffectiveId,
        filament_checked::model::operation::OperationDeclaration,
        Location,
        Location,
    )> = self_time_sources
        .iter()
        .enumerate()
        .filter_map(|(index, source)| {
            let TimeSourceKind::Tick { .. } = source.source else {
                return None;
            };
            let key = source.tick_operation_key.as_ref()?;
            let model = models.iter().find(|model| source.times(model))?;
            let (declaring, name) = model.operation_anchor_declaration(key)?;
            let operation = scope
                .operation_declaration(declaring.clone(), &name)?
                .clone();
            Some((
                index,
                declaring,
                operation,
                root(Origin::TypeDeclaration {
                    name: time_source_origin(index),
                }),
                root(Origin::TypeDeclaration {
                    name: time_operation_origin(index),
                }),
            ))
        })
        .collect();
    for (_, declaring, operation, location, reference) in &timed_operations {
        anchors.push(lowering::AnchorInput {
            declaring: declaring.clone(),
            operation,
            location,
            reference,
        });
    }
    if let Err(refusal) = lowering.register_frame_occurrences(&anchors) {
        refusals.push(refusal);
    }
    for (index, declaring, operation, location, reference) in &timed_operations {
        let anchor = lowering::AnchorInput {
            declaring: declaring.clone(),
            operation,
            location,
            reference,
        };
        match lowering.time_source_anchor(&anchor) {
            Ok(key) => self_time_sources[*index].tick_operation_anchor = Some(key),
            Err(refusal) => refusals.push(refusal),
        }
    }
    // FSpec FR-322 "Timed-model nodes": the `clock_place` template of
    // each clock of each dense model, located at its time declaration,
    // which a `presence_read` and a clause name, before any clause whose
    // body reads a presence (FSpec FR-322 `CW-05`).
    for model in &mut timed_models {
        let Some((index, source)) = self_time_sources
            .iter()
            .enumerate()
            .find(|(_, source)| model.is_timed_by(source))
        else {
            continue;
        };
        let declaration = root(Origin::TypeDeclaration {
            name: time_source_origin(index),
        });
        match lowering.clock_places(model.clocks(), source.model_node.clone(), &declaration) {
            Ok(places) => model.set_place_nodes(places),
            Err(refusal) => refusals.push(refusal),
        }
    }
    // FR-488: the `operation_anchor` of each `align skip` operation.
    let mut hyper_align: Vec<Vec<filament_exact::NodeKey>> = vec![Vec::new(); checked_hyper.len()];
    for (clause_index, _, declaring, operation, location) in &hyper_skipped {
        let anchor = lowering::AnchorInput {
            declaring: declaring.clone(),
            operation,
            location,
            reference: location,
        };
        match lowering.align_skip_anchor(&anchor) {
            Ok(key) => hyper_align[*clause_index].push(key),
            Err(refusal) => refusals.push(refusal),
        }
    }
    // S3 resolves every listed operation, so a clause whose anchors fall
    // short of its list is a broken invariant, never a silent drop.
    for (clause, align) in checked_hyper.iter().zip(&hyper_align) {
        if align.len() != clause.align_skip().len() && refusals.is_empty() {
            refusals.push(SemanticCheckRefusal {
                location: root(Origin::Expression),
                cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "S3",
                        "align-skip-operation-resolves",
                    ),
                )))),
            });
        }
    }
    // FR-104: each state clause after every function it may call,
    // minting its node identity and recording its `claim` occurrence.
    // FR-114: each protocol attempt, bound (S3) to its
    // operation, lowered to that operation's `operation_anchor` and
    // `frame` node identity through the same machinery a `pre`/`post`
    // clause's own binding calls (`Lowering::protocol_attempt`) -- no
    // second frame node concept. Clauses and attempts are lowered in one
    // pass, in source order of their declarations (SR-770 FND-004), so
    // the `anchor` occurrences of an operation named by both get
    // ordinals in source order, as FR-114 "Behavior" requires.
    enum Lowerable {
        Clause(usize),
        Attempt(usize, usize),
        Template(usize, usize),
    }
    let mut lowering_order: Vec<(usize, Lowerable)> = state_clause_forms
        .iter()
        .enumerate()
        .map(|(index, form)| (form.spans.declaration.start, Lowerable::Clause(index)))
        .collect();
    for (protocol_index, bindings) in protocol_bindings.iter().enumerate() {
        let source_protocol_index = original_protocol_index(&protocol_places, protocol_index);
        let declarations = self_protocols
            .get(source_protocol_index)
            .map(|protocol| protocol.declarations.as_slice())
            .unwrap_or_default();
        for (attempt_index, bound) in bindings.iter().enumerate() {
            let start = declarations
                .get(bound.declaration)
                .map(|declaration| declaration.name.span.start)
                .unwrap_or_default();
            lowering_order.push((start, Lowerable::Attempt(protocol_index, attempt_index)));
        }
    }
    for (protocol_index, checked) in checked_protocols.iter().enumerate() {
        let source_protocol_index = original_protocol_index(&protocol_places, protocol_index);
        let forms = self_protocols
            .get(source_protocol_index)
            .map(|protocol| protocol.compensations.as_slice())
            .unwrap_or_default();
        for template_index in 0..checked.obligations.compensations().len() {
            let start = forms
                .get(template_index)
                .map(|form| form.name.span.start)
                .unwrap_or_default();
            lowering_order.push((start, Lowerable::Template(protocol_index, template_index)));
        }
    }
    lowering_order.sort_by_key(|(start, _)| *start);
    let mut lowered_templates: Vec<Vec<Option<lowering::LoweredAttempt>>> = checked_protocols
        .iter()
        .map(|checked| {
            std::iter::repeat_with(|| None)
                .take(checked.obligations.compensations().len())
                .collect()
        })
        .collect();
    let mut lowered_clauses: Vec<Option<lowering::LoweredClause>> = std::iter::repeat_with(|| None)
        .take(state_clause_forms.len())
        .collect();
    let mut lowered_attempts: Vec<Vec<Option<lowering::LoweredAttempt>>> = protocol_bindings
        .iter()
        .map(|bindings| {
            std::iter::repeat_with(|| None)
                .take(bindings.len())
                .collect()
        })
        .collect();
    for (_, item) in lowering_order {
        match item {
            Lowerable::Clause(index) => {
                let (Some(form), Some(typed), Some(location), Some(name_location), Some(slot)) = (
                    state_clause_forms.get(index),
                    typed_clauses.get(index),
                    clause_locations.get(index),
                    clause_name_locations.get(index),
                    lowered_clauses.get_mut(index),
                ) else {
                    continue;
                };
                let input = lowering::StateClauseInput {
                    kind: form.kind,
                    location,
                    name_location,
                    context: form.context.clone(),
                    anchor: form
                        .operation
                        .as_ref()
                        .map(|operation| lowering::AnchorInput {
                            declaring: operation.declaring().clone(),
                            operation: &operation.declaration(),
                            location,
                            reference: location,
                        }),
                    parameters: &typed.parameters,
                    body: typed.body.root(),
                    body_slots: &typed.slot_names,
                    population_types: &typed.population_types,
                    execution_point: form.execution_point.clone(),
                };
                match lowering.state_clause(&input) {
                    Ok(lowered) => *slot = Some(lowered),
                    Err(refusal) => refusals.push(refusal),
                }
            }
            Lowerable::Attempt(protocol_index, attempt_index) => {
                let (Some(bound), Some(location), Some(slot)) = (
                    protocol_bindings
                        .get(protocol_index)
                        .and_then(|bindings| bindings.get(attempt_index)),
                    attempt_locations
                        .get(protocol_index)
                        .and_then(|locations| locations.get(attempt_index)),
                    lowered_attempts
                        .get_mut(protocol_index)
                        .and_then(|lowered| lowered.get_mut(attempt_index)),
                ) else {
                    continue;
                };
                let input = lowering::AttemptInput {
                    location,
                    anchor: lowering::AnchorInput {
                        declaring: bound.operation.declaring().clone(),
                        operation: &bound.operation.declaration(),
                        location,
                        reference: location,
                    },
                    frame_population: bound.frame_population.clone(),
                };
                match lowering.protocol_attempt(&input) {
                    Ok(lowered) => *slot = Some(lowered),
                    Err(refusal) => refusals.push(refusal),
                }
            }
            Lowerable::Template(protocol_index, template_index) => {
                let (Some(template), Some(location), Some(slot)) = (
                    checked_protocols.get(protocol_index).and_then(|checked| {
                        checked.obligations.compensations().get(template_index)
                    }),
                    template_locations
                        .get(protocol_index)
                        .and_then(|locations| locations.get(template_index)),
                    lowered_templates
                        .get_mut(protocol_index)
                        .and_then(|lowered| lowered.get_mut(template_index)),
                ) else {
                    continue;
                };
                let input = lowering::AttemptInput {
                    location,
                    anchor: lowering::AnchorInput {
                        declaring: template.operation().declaring().clone(),
                        operation: &template.operation().declaration(),
                        location,
                        reference: location,
                    },
                    frame_population: template
                        .frame_population()
                        .map(state_clause::PopulationDomain::of_provider),
                };
                match lowering.protocol_attempt(&input) {
                    Ok(lowered) => *slot = Some(lowered),
                    Err(refusal) => refusals.push(refusal),
                }
            }
        }
    }
    // FR-180: lower every checked model relation once state-clause nodes
    // and operation anchors are available for its closed FR-477 joins.
    let mut lowered_relations = Vec::with_capacity(checked_relations.len());
    for (index, relation) in checked_relations.iter().enumerate() {
        let Some(operations) = relation_operations.get(index) else {
            continue;
        };
        let anchors: Vec<lowering::AnchorInput<'_>> = operations
            .iter()
            .map(|(declaring, operation, location)| lowering::AnchorInput {
                declaring: declaring.clone(),
                operation,
                location,
                reference: location,
            })
            .collect();
        let mut subjects = Vec::new();
        let mut seen_aliases = BTreeSet::new();
        for alias in relation.execution_aliases() {
            if !seen_aliases.insert(alias) {
                continue;
            }
            let Some(model) = scope.declared_model(models, relation.name.as_str(), alias.as_str())
            else {
                refusals.push(SemanticCheckRefusal {
                    location: hyper_clause::lowering::hyper_location(
                        index,
                        hyper_clause::lowering::Site::Relation(index),
                    ),
                    cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
                        filament_semantic_value::catalog::InternalFault::new(
                            "S4",
                            "step-relation-subject-selected",
                        ),
                    )))),
                });
                continue;
            };
            match model_root_key(model.selection()) {
                Ok(key) => subjects.push((alias.clone(), key)),
                Err(_) => refusals.push(SemanticCheckRefusal {
                    location: hyper_clause::lowering::hyper_location(
                        index,
                        hyper_clause::lowering::Site::Relation(index),
                    ),
                    cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
                        filament_semantic_value::catalog::InternalFault::new(
                            "S4",
                            "step-relation-model-root-keyed",
                        ),
                    )))),
                }),
            }
        }
        match lowering.step_relation(&lowering::StepRelationInput {
            index,
            relation,
            anchors: &anchors,
            subjects: &subjects,
            state_forms: &state_clause_forms,
            state_nodes: &lowered_clauses,
        }) {
            Ok(lowered) => lowered_relations.push(lowered),
            Err(refusal) => {
                refusals.push(refusal);
                if cancel.tripped().is_some() {
                    return Err(refusals);
                }
            }
        }
    }
    // FR-105 "Boolean model-field transitions": the derived
    // `state`/`transition` node of each eligible (operation, Boolean
    // field) pair, from the lowered `pre` and `post` clauses.
    if refusals.is_empty() {
        let transition_clauses: Vec<lowering::TransitionClause<'_>> = state_clause_forms
            .iter()
            .zip(&lowered_clauses)
            .zip(&clause_locations)
            .filter_map(|((form, lowered), location)| {
                let operation = form.operation.as_ref()?;
                Some(lowering::TransitionClause {
                    kind: form.kind,
                    name: form.name.as_str(),
                    source_order: form.spans.declaration.start,
                    location,
                    context: form.context.clone(),
                    declaring: operation.declaring().clone(),
                    operation: &operation.declaration(),
                    has_execution_point: form.execution_point.is_some(),
                    lowered: lowered.as_ref()?,
                })
            })
            .collect();
        if let Err(refusal) = lowering.state_transitions(&transition_clauses) {
            refusals.push(refusal);
            if cancel.tripped().is_some() {
                return Err(refusals);
            }
        }
    }
    // FR-092: the node of each protocol that holds an `attempt`, now that
    // the operation anchors and state clauses its attempts name are keyed.
    let attempt_nodes_written = refusals.is_empty();
    if attempt_nodes_written {
        let attempts: Vec<Vec<lowering::AttemptNodes>> = protocol_bindings
            .iter()
            .zip(&lowered_attempts)
            .map(|(bindings, lowered)| {
                bindings
                    .iter()
                    .zip(lowered)
                    .filter_map(|(bound, lowered)| {
                        let contracts = bound
                            .contracts
                            .iter()
                            .map(|&index| {
                                lowered_clauses
                                    .get(index)
                                    .and_then(Option::as_ref)
                                    .map(|clause| clause.key.clone())
                            })
                            .collect::<Option<Vec<_>>>()?;
                        Some(lowering::AttemptNodes {
                            declaration: bound.declaration,
                            anchor: lowered.as_ref()?.binding.anchor.clone(),
                            contracts,
                        })
                    })
                    .collect()
            })
            .collect();
        let compensations: Vec<Vec<lowering::CompensationNodes>> = checked_protocols
            .iter()
            .zip(&lowered_templates)
            .map(|(checked, lowered)| {
                checked
                    .obligations
                    .compensations()
                    .iter()
                    .enumerate()
                    .filter_map(|(declaration, _)| {
                        Some(lowering::CompensationNodes {
                            declaration,
                            anchor: lowered.get(declaration)?.as_ref()?.binding.anchor.clone(),
                        })
                    })
                    .collect()
            })
            .collect();
        match protocol_reference::inputs(&self_protocols, &protocol_places, &checked_protocols) {
            Ok(inputs) => {
                // QSL-4214: lower a temporal clause with protocol fairness
                // targets when the protocol that requires it is keyed. It
                // runs only once every protocol the clause targets has
                // recorded its nodes. Order limit: if P2 requires a clause
                // that targets P, declared after P2, the hook does not lower
                // it for P2 (P2 refuses `MissingName`) and the protocols
                // after P2 are not keyed. A two-pass order would lift it.
                let mut lower_required = |lowering: &mut lowering::Lowering<'_>, source: usize| {
                    let Some(&dense) = temporal_positions.get(&source) else {
                        return;
                    };
                    let ready = checked_temporal.get(dense).is_some_and(|(_, c, _)| {
                        c.0.protocol_fairness()
                            .iter()
                            .all(|fairness| lowering.has_protocol_members(fairness.protocol()))
                    });
                    if ready && deferred_protocol_fairness.contains(&dense) && hooked.insert(dense)
                    {
                        lower_temporal(
                            lowering,
                            &mut refusals,
                            &checked_temporal,
                            dense,
                            &mut lowered_temporal,
                        );
                    }
                };
                if let Err(refusal) = lowering.protocol_nodes_with_attempts(
                    &inputs,
                    &attempts,
                    &compensations,
                    &mut lower_required,
                ) {
                    refusals.push(refusal);
                    if cancel.tripped().is_some() {
                        return Err(refusals);
                    }
                }
            }
            Err(refusal) => {
                refusals.push(refusal);
                if cancel.tripped().is_some() {
                    return Err(refusals);
                }
            }
        }
    }
    for index in deferred_protocol_fairness {
        if hooked.contains(&index) {
            continue;
        }
        lower_temporal(
            lowering,
            &mut refusals,
            &checked_temporal,
            index,
            &mut lowered_temporal,
        );
    }
    // FR-375: a protocol subject's abstract side names the emitted
    // protocol clause node. Resolve it after dependency-ordered protocol
    // lowering (and after attempt-bearing clauses receive their nodes).
    for checked in &mut refinements {
        let AbstractSide::Protocol { clause, dependency } = &checked.abstract_side else {
            continue;
        };
        checked.abstract_protocol = if let Some(dependency) = dependency {
            scope
                .imported_packages()
                .find(|import| import.identity == *dependency)
                .and_then(|import| import.graph.protocol_clause_key(clause))
                .cloned()
        } else {
            self_protocols
                .iter()
                .position(|protocol| protocol.name.name == *clause)
                .and_then(|index| lowering.protocol_key(index, &root(Origin::Expression)).ok())
        };
        if let Some(dependency) = dependency {
            checked.abstract_external_subject_node = scope
                .imported_packages()
                .find(|import| import.identity == *dependency)
                .and_then(|import| {
                    import
                        .graph
                        .model_roots()
                        .find(|(selection, _)| {
                            selection.identity == checked.abstract_model_selection.identity
                        })
                        .map(|(_, root)| root)
                });
        }
    }
    // FSpec FR-368: each clause's own node, its subject's derived-item
    // anchor; a clause with no node keeps none.
    for (index, place) in protocol_places.iter().enumerate() {
        if let Some(checked) = place.and_then(|place| checked_protocols.get_mut(place)) {
            checked.node = lowering.protocol_key(index, &root(Origin::Expression)).ok();
        }
    }
    // FR-135: the clause a refinement's rows select, by its node. This
    // follows temporal lowering because a selected protocol may require
    // one of those clause nodes.
    for (checked, selected) in refinements.iter_mut().zip(&selected_protocols) {
        let Some(selected) = selected else {
            continue;
        };
        match lowering.protocol_key(selected.protocol(), &root(Origin::Expression)) {
            Ok(key) => checked.concrete_protocol = Some(key),
            Err(refusal)
                if self_emit_unwritten_protocols
                    && matches!(
                        refusal.cause.as_ref(),
                        CheckCause::ProtocolReference(cause)
                            if cause.construct().is_some()
                    ) => {}
            Err(refusal)
                if !attempt_nodes_written
                    && matches!(
                        refusal.cause.as_ref(),
                        CheckCause::ProtocolReference(cause)
                            if cause.construct()
                                == Some(ProtocolConstruct::ReferenceToAttemptProtocol)
                    ) => {}
            Err(refusal) => {
                refusals.push(selected.unkeyed(refusal));
                if cancel.tripped().is_some() {
                    return Err(refusals);
                }
            }
        }
    }
    checkin!(cx; checked_hyper,checked_protocols,checked_relations,checked_temporal,lowered_temporal,protocol_bindings,protocol_places,refinements,refusals,selected_protocols,self_emit_unwritten_protocols,self_protocols,self_time_sources,state_clause_forms,timed_models,typed_clauses,attempt_locations,clause_locations,hyper_align,lowered_attempts,lowered_clauses,lowered_relations,lowered_templates,template_locations);
    Ok(())
}

#[implements("FSpec-FR-322-AC-480")]
pub(super) fn stage_lower_remaining<'a>(
    cx: &mut Cx<'_>,
    lowering: &mut lowering::Lowering<'a>,
    scope: &Scope,
    models: &[AdmittedModel],
    checked_syntheses: &'a Vec<CheckedSynthesis>,
) -> Result<(), Vec<SemanticCheckRefusal>> {
    let cancel = &cx.cancel.get().clone();
    checkout!(cx; checked_extension_forms,checked_finite_hyper,checked_hybrid_claim_list,checked_hybrid_models,checked_hyper,checked_state_graph_claims,clause_locations,hyper_align,package_unit_ids,probabilistic_model,refinements,refusals,self_dimension_equivalences,self_nominal_spans,self_terminals,self_time_sources,self_units,signatures,site_spans,terminals,timed_models,type_invariant_carried,type_invariants,type_nodes,type_spans);
    // FR-488: each emitted hyper clause over `behaviours`, after every
    // function its conditions may call.
    let mut lowered_hyper = Vec::with_capacity(checked_hyper.len());
    for (index, clause) in checked_hyper.iter().enumerate() {
        let align = hyper_align.get(index).map_or(&[][..], Vec::as_slice);
        if align.len() != clause.align_skip().len() {
            continue;
        }
        let mut subject_roots = Vec::with_capacity(clause.aliases().len());
        for alias in clause.aliases() {
            let root = scope
                .declared_model(models, clause.name(), alias.as_str())
                .and_then(|model| model_root_key(model.selection()).ok());
            match root {
                Some(root) => subject_roots.push(root),
                None => refusals.push(SemanticCheckRefusal {
                    location: hyper_clause::lowering::hyper_location(
                        index,
                        hyper_clause::lowering::Site::Claim,
                    ),
                    cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
                        filament_semantic_value::catalog::InternalFault::new(
                            "S4",
                            "hyper-subject-model-root-keyed",
                        ),
                    )))),
                }),
            }
        }
        if subject_roots.len() != clause.aliases().len() {
            continue;
        }
        match lowering.hyper_clause(&lowering::HyperClauseInput {
            index,
            clause,
            align_skip: align,
            subject_roots: &subject_roots,
        }) {
            Ok(lowered) => lowered_hyper.push(lowered),
            Err(refusal) => {
                refusals.push(refusal);
                if cancel.tripped().is_some() {
                    return Err(refusals);
                }
            }
        }
    }
    let mut lowered_finite_hyper = Vec::with_capacity(checked_finite_hyper.len());
    for (finite_index, clause) in checked_finite_hyper.iter().enumerate() {
        match lowering.finite_hyper_clause(&lowering::FiniteHyperClauseInput {
            index: checked_hyper.len() + finite_index,
            clause,
        }) {
            Ok(lowered) => lowered_finite_hyper.push(lowered),
            Err(refusal) => refusals.push(refusal),
        }
    }
    // FR-410: each checked state-graph claim, after every function its
    // predicates may call.
    let mut lowered_state_graph = Vec::with_capacity(checked_state_graph_claims.len());
    for (index, claim) in checked_state_graph_claims.iter().enumerate() {
        match lowering.state_graph_claim(&lowering::StateGraphClaimInput { index, claim }) {
            Ok(lowered) => lowered_state_graph.push(lowered),
            Err(refusal) => {
                refusals.push(refusal);
                if cancel.tripped().is_some() {
                    return Err(refusals);
                }
            }
        }
    }
    let mut lowered_syntheses = Vec::with_capacity(checked_syntheses.len());
    for checked in checked_syntheses {
        let index = checked.source_index();
        let location = lowering::synthesis_location(index, &checked.form.name.name);
        let Origin::TypeDeclaration { name } = &location.origin else {
            continue;
        };
        type_spans.insert(name.clone(), checked.form.span);
        let satisfies = lowering::synthesis_satisfies_location(index, &checked.form.name.name);
        if let Origin::TypeDeclaration { name } = satisfies.origin {
            site_spans.insert(name, checked.form.satisfies.spans.clone());
        }
        if let Some(objective) = &checked.form.objective {
            let objective_site =
                lowering::synthesis_objective_location(index, &checked.form.name.name);
            if let Origin::TypeDeclaration { name } = objective_site.origin {
                site_spans.insert(name, objective.expression.spans.clone());
            }
        }
        match lowering.synthesis_request(index, checked) {
            Ok(key) => lowered_syntheses.push(key),
            Err(refusal) => refusals.push(refusal),
        }
    }
    // FSpec FR-640: the nodes each checked random parameter and
    // workload refers to.
    let lowered_rewards = match lowering.probabilistic_declarations(&probabilistic_model) {
        Ok(keys) => keys,
        Err(refusal) => {
            refusals.push(refusal);
            if cancel.tripped().is_some() {
                return Err(refusals);
            }
            Vec::new()
        }
    };
    // FR-498: each checked probabilistic claim's node.
    let lowered_probabilistic =
        match lowering.probabilistic_claims(&probabilistic_model, &lowered_rewards) {
            Ok(keys) => Some(keys),
            Err(refusal) => {
                refusals.push(refusal);
                if cancel.tripped().is_some() {
                    return Err(refusals);
                }
                None
            }
        };
    // FSpec FR-322 "Clock-reading predicate expression": each timed
    // model lists the constraints the claims name on its clocks.
    for claimed in lowering.claim_constraints() {
        if !timed_models
            .iter_mut()
            .any(|model| model.add_claim_constraint(claimed))
        {
            refusals.push(SemanticCheckRefusal {
                location: root(Origin::Expression),
                cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "S3",
                        "clock-predicate-constraint-names-a-timed-clock",
                    ),
                )))),
            });
        }
    }
    // FR-447, FSpec FR-481: each checked hybrid model, then each claim
    // over one, after every function their terms may call.
    let mut lowered_hybrids = Vec::with_capacity(checked_hybrid_models.len());
    for (index, model) in checked_hybrid_models.iter().enumerate() {
        match lowering.hybrid_model(&lowering::HybridModelInput {
            index,
            model,
            signatures: signatures.as_slice(),
        }) {
            Ok(lowered) => lowered_hybrids.push(lowered),
            Err(refusal) => {
                refusals.push(refusal);
                if cancel.tripped().is_some() {
                    return Err(refusals);
                }
            }
        }
    }
    let mut lowered_hybrid_claims = Vec::with_capacity(checked_hybrid_claim_list.len());
    if lowered_hybrids.len() == checked_hybrid_models.len() {
        for (index, claim) in checked_hybrid_claim_list.iter().enumerate() {
            let (Some(model), Some(lowered)) = (
                checked_hybrid_models.get(claim.model.get()),
                lowered_hybrids.get(claim.model.get()),
            ) else {
                continue;
            };
            match lowering.hybrid_claim(&lowering::HybridClaimInput {
                index,
                claim,
                model,
                lowered,
                signatures: signatures.as_slice(),
            }) {
                Ok(lowered) => lowered_hybrid_claims.push((index, lowered)),
                Err(refusal) => {
                    refusals.push(refusal);
                    if cancel.tripped().is_some() {
                        return Err(refusals);
                    }
                }
            }
        }
    }
    // FR-354, FSpec FR-469: each checked declaration form of a selected
    // extension, after every function its clause values may call.
    // A node-kind clause references its target form's node, so each
    // form is lowered after the forms it names.
    let mut lowered_extensions: Vec<Option<filament_exact::NodeKey>> =
        vec![None; checked_extension_forms.len()];
    let mut pending: Vec<usize> = (0..checked_extension_forms.len()).collect();
    while !pending.is_empty() {
        let before = pending.len();
        pending.retain(|&index| {
            let Some(form) = &checked_extension_forms[index] else {
                return false;
            };
            let ready = form.clauses.iter().all(|clause| match clause.value {
                extension::ClauseValue::Form(target) => lowered_extensions[target].is_some(),
                extension::ClauseValue::Checked(_) => true,
            });
            if !ready || cancel.tripped().is_some() {
                return true;
            }
            match lowering.extension_form(&lowering::ExtensionFormInput {
                index,
                form,
                lowered: &lowered_extensions,
            }) {
                Ok(key) => lowered_extensions[index] = Some(key),
                Err(refusal) => refusals.push(refusal),
            }
            false
        });
        if cancel.tripped().is_some() {
            return Err(refusals);
        }
        if pending.len() == before {
            break;
        }
    }
    // FR-411, FSpec FR-476: each checked `terminal` declaration, after
    // every function its predicate may call.
    let mut lowered_terminals = Vec::with_capacity(terminals.len());
    for (index, declaration) in self_terminals.iter().enumerate() {
        let Some(checked) = terminals.iter().find(|checked| {
            checked.model == declaration.model && checked.package == declaration.package
        }) else {
            continue;
        };
        match lowering.terminal(&lowering::TerminalInput {
            index,
            model: &declaration.model,
            package: &declaration.package,
            declaration: &checked.declaration,
            slot_names: &checked.slot_names,
        }) {
            Ok(key) => lowered_terminals.push((
                index,
                (declaration.model.clone(), declaration.package.clone()),
                key,
            )),
            Err(refusal) => {
                refusals.push(refusal);
                if cancel.tripped().is_some() {
                    return Err(refusals);
                }
            }
        }
    }
    // FR-366, FSpec FR-832: each carried type invariant's original
    // level-zero receiver and checked Boolean body, after every function
    // the body may call.
    for (index, invariant) in type_invariants.iter_mut().enumerate() {
        if !type_invariant_carried[index] {
            continue;
        }
        match lowering.type_invariant(invariant) {
            Ok(lowered) => invariant.lowered = Some(lowered),
            Err(refusal) => {
                refusals.push(refusal);
                if cancel.tripped().is_some() {
                    return Err(refusals);
                }
            }
        }
    }
    // FR-230, FSpec FR-322 "Timed-model nodes": each `urgent when`
    // predicate's expression node, which its `urgency` node references.
    for model in &mut timed_models {
        let mut lowered = Vec::new();
        for (index, predicate) in model.urgency_predicates() {
            let Some(filament_checked::model::timed::CheckedUrgency::When {
                context,
                alternatives,
                ..
            }) = model.urgency().get(index)
            else {
                continue;
            };
            let sites: Vec<_> = predicate
                .sites
                .iter()
                .map(|(site, _)| timed_model::site_location(site))
                .collect();
            match lowering.timed_state(
                model.clocks(),
                context.clone(),
                alternatives,
                model
                    .facts()
                    .urgency()
                    .get(index)
                    .map_or(&[][..], |facts| facts.alternatives()),
                &sites,
            ) {
                Ok(key) => lowered.push((index, key)),
                Err(refusal) => {
                    refusals.push(refusal);
                    if cancel.tripped().is_some() {
                        return Err(refusals);
                    }
                }
            }
        }
        model.set_urgency_predicate_nodes(lowered);
    }
    // FR-230, FSpec FR-322 "Clause nodes": the terms of the guards,
    // resets and time invariants of each model S4 writes whole.
    for model in &mut timed_models {
        if model.unwritten().is_some() {
            continue;
        }
        let Some(source) = self_time_sources
            .iter()
            .position(|source| model.is_timed_by(source))
        else {
            continue;
        };
        let declaration = root(Origin::TypeDeclaration {
            name: time_source_origin(source),
        });
        let name = model.model().to_owned();
        let part_site = |guard: usize, part: usize| {
            timed_model::site_location(&timed_model::guard_part_site(&name, guard, part))
        };
        let invariant_site = |invariant: usize, alternative: usize| {
            timed_model::site_location(&timed_model::invariant_site(&name, invariant, alternative))
        };
        let input = lowering::TimedClauseInput {
            model,
            clause_locations: &clause_locations,
            declaration: &declaration,
            part_site: &part_site,
            invariant_site: &invariant_site,
        };
        match lowering.timed_clauses(&input) {
            Ok(nodes) => model.set_clause_nodes(nodes),
            Err(refusal) => {
                refusals.push(refusal);
                if cancel.tripped().is_some() {
                    return Err(refusals);
                }
            }
        }
    }
    for composite in scope.types().composites() {
        // Opaque runtime identity shapes acquire their node and occurrence
        // only when a source read or capture references the identity type.
        if step_read::identity_of_key(&composite.key()).is_some() {
            continue;
        }
        match lowering.composite_node(composite.key()) {
            Ok(node) => {
                type_nodes.push((
                    node.clone(),
                    identity::CheckedTypeNode::Composite {
                        node,
                        declaration: composite.key(),
                        form: composite.shape().into(),
                    },
                ));
            }
            Err(refusal) => {
                refusals.push(refusal);
                if cancel.tripped().is_some() {
                    return Err(refusals);
                }
            }
        }
    }
    // FR-094: selected model type references root their named units even
    // when no expression reaches a unit-typed member.
    if let Err(refusal) =
        lowering.model_type_unit_nodes(&check::declared_unit_ids(&self_units, &package_unit_ids))
    {
        refusals.push(refusal);
        if cancel.tripped().is_some() {
            return Err(refusals);
        }
    }
    let declared_nominal_nodes: Vec<_> = self_nominal_spans.keys().cloned().collect();
    if let Err(refusal) = lowering.declared_nominal_nodes(&declared_nominal_nodes) {
        refusals.push(refusal);
        if cancel.tripped().is_some() {
            return Err(refusals);
        }
    }
    // FR-092 rule 1: every admitted enum's declaration and member nodes,
    // which enum types and enum literals name by key.
    for enum_binding in scope.enums() {
        if let Err(refusal) = lowering.enum_nodes(enum_binding) {
            refusals.push(refusal);
            if cancel.tripped().is_some() {
                return Err(refusals);
            }
        }
    }
    // FR-094 "Dimension equivalence": one node per admitted equivalence,
    // whether or not a quantity type names either dimension.
    if let Err(refusal) = lowering.dimension_equivalence_nodes(&self_dimension_equivalences) {
        refusals.push(refusal);
        if cancel.tripped().is_some() {
            return Err(refusals);
        }
    }
    // FR-375: each class catalog, lowered once its protocol clauses'
    // nodes exist; a node no other declaration located takes its one
    // `generated` occurrence at the refinement.
    for checked in &mut refinements {
        let Some(catalog) = checked.class_catalog.as_ref() else {
            continue;
        };
        let location = root(Origin::TypeDeclaration {
            name: refinement_origin(checked.name()),
        });
        match lowering.class_catalog_keys(catalog, &location) {
            Ok(keys) => checked.class_catalog_keys = keys,
            Err(refusal) => {
                refusals.push(refusal);
                if cancel.tripped().is_some() {
                    return Err(refusals);
                }
            }
        }
    }
    // FR-375: each refinement's rows, keyed once its catalog is, each
    // row expression located at its own site. A refinement whose
    // catalog names a node not written yet is not emitted, so its rows
    // are not keyed.
    let mut refinement_booleans = std::collections::BTreeMap::new();
    for checked in &mut refinements {
        if checked.class_catalog.is_some() && checked.class_catalog_keys.is_none() {
            continue;
        }
        for row in checked.rows() {
            site_spans.insert(row.site.clone(), row.spans.clone());
        }
        let location = root(Origin::TypeDeclaration {
            name: refinement_origin(checked.name()),
        });
        match lowering.refinement_rows(checked, &location) {
            Ok(rows) => checked.row_keys = Some(rows),
            Err(refusal) => {
                refusals.push(refusal);
                if cancel.tripped().is_some() {
                    return Err(refusals);
                }
            }
        }
        // FR-144: the `Boolean` result bound of the refinement's record.
        match lowering.refinement_result_type(&location) {
            Ok(boolean) => {
                refinement_booleans.insert(checked.name().to_owned(), boolean);
            }
            Err(refusal) => {
                refusals.push(refusal);
                if cancel.tripped().is_some() {
                    return Err(refusals);
                }
            }
        }
    }
    if !refusals.is_empty() {
        return Err(refusals);
    }
    lowering
        .operation_effect_nodes()
        .map_err(|refusal| vec![refusal])?;
    checkin!(cx; checked_extension_forms,checked_finite_hyper,checked_hybrid_claim_list,checked_hybrid_models,checked_hyper,checked_state_graph_claims,clause_locations,hyper_align,package_unit_ids,probabilistic_model,refinements,refusals,self_dimension_equivalences,self_nominal_spans,self_terminals,self_time_sources,self_units,signatures,site_spans,terminals,timed_models,type_invariant_carried,type_invariants,type_nodes,type_spans,lowered_finite_hyper,lowered_hybrid_claims,lowered_hyper,lowered_probabilistic,lowered_rewards,lowered_state_graph,lowered_syntheses,lowered_terminals,refinement_booleans);
    Ok(())
}

pub(super) fn stage_finish_lowering(
    cx: &mut Cx<'_>,
    lowering: lowering::Lowering<'_>,
    lowered_temporal: &[Option<lowering::LoweredTemporalClause>],
) -> Result<lowering::Lowered, Vec<SemanticCheckRefusal>> {
    checkout!(cx; lowered_clauses);
    let generated = lowering::generated_location();
    let lowered = lowering
        .finish(&generated)
        .map_err(|refusal| vec![refusal])?;
    let settled_clause_keys: Option<Vec<filament_exact::NodeKey>> = lowered_clauses
        .iter()
        .map(|clause| {
            clause
                .as_ref()
                .and_then(|clause| lowered.resolve_node_ref(&clause.key))
        })
        .collect();
    let settled_temporal_keys: Option<Vec<filament_exact::NodeKey>> = lowered_temporal
        .iter()
        .map(|clause| {
            clause
                .as_ref()
                .and_then(|clause| lowered.resolve_node_ref(&clause.key))
        })
        .collect();
    checkin!(cx; lowered_clauses,settled_clause_keys,settled_temporal_keys);
    Ok(lowered)
}

/// Order and key the lowered nodes, then assemble the contract frames, the
/// semantic graph and the identities the records are built from.
pub(super) fn stage_assemble_lowered(
    cx: &mut Cx<'_>,
    lowered: lowering::Lowered,
) -> Result<(), Vec<SemanticCheckRefusal>> {
    checkout!(cx; checked_protocols,lowered_attempts,lowered_clauses,lowered_templates,occurrences,protocol_bindings,protocol_places,regions,site_spans,state_clause_forms,settled_clause_keys);
    // FR-380: a population node's `Type` occurrences take their ordinals
    // in ascending source order, whichever writer recorded one first.
    occurrences.order_by(
        family::OccurrenceRole::Type,
        &lowered.population_nodes,
        |location| regions.region(location).map(|region| region.start()),
    );
    let parameter_spans = lowered.parameter_spans;
    let source_parameter_nodes = lowered.source_parameter_nodes;
    let checked_node_keys = lowered.checked_node_keys;
    let use_captures = lowered.use_captures;
    // Every clause and attempt lowered above (a failed one refused, and
    // `refusals` is empty here); a slot left empty is an internal fault,
    // never a silent omission.
    let settled_clauses: Vec<lowering::LoweredClause> = lowered_clauses
        .into_iter()
        .collect::<Option<_>>()
        .ok_or_else(unlowered)?;
    let settled_attempts: Vec<Vec<lowering::LoweredAttempt>> = lowered_attempts
        .into_iter()
        .map(|lowered| lowered.into_iter().collect::<Option<_>>())
        .collect::<Option<_>>()
        .ok_or_else(unlowered)?;
    let settled_templates: Vec<Vec<lowering::LoweredAttempt>> = lowered_templates
        .into_iter()
        .map(|lowered| lowered.into_iter().collect::<Option<_>>())
        .collect::<Option<_>>()
        .ok_or_else(unlowered)?;
    // Each contract entry's own checked identity (FR-114 "Outputs"),
    // captured before `settled_clauses` is consumed below.
    let lowered_clause_keys = settled_clause_keys.ok_or_else(unlowered)?;
    // FR-115: each operation a `pre`/`post` clause or an attempt names,
    // with the frame node lowering bound it to (FR-105, FR-114).
    let clause_frames = state_clause_forms
        .iter()
        .zip(&settled_clauses)
        .filter_map(|(form, lowered)| Some((form.operation.as_ref()?, lowered.binding.as_ref()?)));
    let attempt_frames = protocol_bindings
        .iter()
        .zip(&settled_attempts)
        .flat_map(|(bindings, lowered)| bindings.iter().zip(lowered))
        .map(|(bound, lowered)| (&bound.operation, &lowered.binding));
    // FR-381: a compensation template names its operation too, bound to the
    // same one anchor and frame node, so a requirement record may reference
    // an operation only a template names.
    let template_frames =
        checked_protocols
            .iter()
            .zip(&settled_templates)
            .flat_map(|(checked, lowered)| {
                checked
                    .obligations
                    .compensations()
                    .iter()
                    .zip(lowered)
                    .map(|(template, lowered)| (template.operation(), &lowered.binding))
            });
    let operation_frames =
        operation_frames(clause_frames.chain(attempt_frames).chain(template_frames));
    // FR-094: `check` is the model correspondence's only writer; it
    // holds exactly the model declaration nodes lowering keyed, and a
    // conflicting entry refused the lowering above (FR-303).
    let (
        semantic_graph,
        mut equality_producer_data,
        mut equality_producer_identities,
        mut dispatch_producer_decisions,
        model_correspondence,
        identities,
        binders,
        mut lowered_protocol_members,
        lowered_related_renames,
        mut related_canonical_positions,
    ) = (
        lowered.graph,
        lowered.equality_producer_data,
        lowered.equality_producer_identities,
        lowered.dispatch_producer_decisions,
        lowered.correspondence,
        lowered.functions,
        lowered.binders,
        lowered.protocol_members,
        lowered.related_renames,
        lowered.related_canonical_positions,
    );
    // Source slots retain every authored clause. Attach the positions
    // captured by the canonical sort, never a lookup by alias or key.
    for checked in &mut checked_protocols {
        checked.terminal_node = lowered_protocol_members
            .get(&checked.name)
            .and_then(|members| members.terminal.clone());
        let mut ordinals = BTreeMap::new();
        for related in &mut checked.slots.related {
            let ordinal = ordinals.entry(related.node).or_insert(0usize);
            let key = (checked.name.clone(), related.node);
            let Some(position) = related_canonical_positions
                .get(&key)
                .and_then(|positions| positions.get(*ordinal))
            else {
                return Err(vec![SemanticCheckRefusal {
                    location: root(Origin::Expression),
                    cause: Box::new(CheckCause::InternalFault(Box::new(
                        KeyFault::UncheckedProtocolFact,
                    ))),
                }]);
            };
            related.canonical_index = Some(*position);
            *ordinal += 1;
        }
        for (node, count) in ordinals {
            if related_canonical_positions
                .remove(&(checked.name.clone(), node))
                .is_none_or(|positions| positions.len() != count)
            {
                return Err(vec![SemanticCheckRefusal {
                    location: root(Origin::Expression),
                    cause: Box::new(CheckCause::InternalFault(Box::new(
                        KeyFault::UncheckedProtocolFact,
                    ))),
                }]);
            }
        }
    }
    if !related_canonical_positions.is_empty() {
        return Err(vec![SemanticCheckRefusal {
            location: root(Origin::Expression),
            cause: Box::new(CheckCause::InternalFault(Box::new(
                KeyFault::UncheckedProtocolFact,
            ))),
        }]);
    }
    // FSpec FR-322-AC-388: a `related` end is named by its record's
    // position in the emitted array, which lowering fixed by sorting and
    // collapsing the records. Locate the end under that name now, in its
    // checked body, its recorded occurrences and its expression
    // bindings, so every route reads one `Location`.
    let related_renames: BTreeMap<String, String> = lowered_related_renames
        .into_iter()
        .filter_map(|(location, name)| match location.origin {
            Origin::TypeDeclaration { name: held } => Some((held, name)),
            _ => None,
        })
        .collect();
    if !related_renames.is_empty() {
        let moved = |location: &Location| match &location.origin {
            Origin::TypeDeclaration { name } => related_renames.get(name).map(|renamed| {
                Location::at(
                    Origin::TypeDeclaration {
                        name: renamed.clone(),
                    },
                    &location.path(),
                )
            }),
            _ => None,
        };
        occurrences.relocate(moved);
        equality_producer_data = relocate_application_rows(equality_producer_data, moved);
        for identity in equality_producer_identities.values_mut() {
            identity.relocate(moved);
        }
        equality_producer_identities =
            relocate_application_rows(equality_producer_identities, moved);
        dispatch_producer_decisions = relocate_application_rows(dispatch_producer_decisions, moved);
        // Duplicate authored `related by` rows that canonicalize to the
        // same emitted record share one source occurrence, just as the
        // lowering's canonical record array does.
        let canonical_related_sites: BTreeSet<_> = related_renames.values().cloned().collect();
        occurrences.deduplicate_locations(|location| match &location.origin {
            Origin::TypeDeclaration { name } => canonical_related_sites.contains(name),
            _ => false,
        });
        for checked in &mut checked_protocols {
            for related in &mut checked.slots.related {
                for end in &mut related.ends {
                    *end = cx.scope.get().facts.relocate(end, moved);
                }
            }
        }
        for members in lowered_protocol_members.values_mut() {
            for expression in &mut members.expressions {
                if let Some(location) = moved(expression.location()) {
                    *expression = filament_checked::construct::checked_protocol_expression_bindings(
                        location,
                        expression.binders().to_vec(),
                    );
                }
            }
        }
        for (held, renamed) in &related_renames {
            if let Some(spans) = site_spans.remove(held) {
                site_spans.entry(renamed.clone()).or_insert(spans);
            }
        }
    }
    // FR-218: bind each already-checked predicate join to its function
    // node key after the function declarations have been lowered.
    for checked_index in protocol_places.iter().flatten().copied() {
        let Some(checked) = checked_protocols.get_mut(checked_index) else {
            return Err(vec![SemanticCheckRefusal {
                location: root(Origin::Expression),
                cause: Box::new(CheckCause::InternalFault(Box::new(
                    KeyFault::UnkeyableRequirements,
                ))),
            }]);
        };
        for pending in std::mem::take(&mut checked.pending_predicate_joins) {
            let identity = identities.get(pending.function).cloned().flatten();
            let Some(identity) = identity else {
                return Err(vec![SemanticCheckRefusal {
                    location: root(Origin::Expression),
                    cause: Box::new(CheckCause::InternalFault(Box::new(
                        KeyFault::UnkeyableRequirements,
                    ))),
                }]);
            };
            checked
                .parallels
                .push(filament_checked::construct::checked_parallel(
                    pending.node,
                    filament_checked::model::protocol::CheckedJoinPolicy::Predicate {
                        function: identity,
                    },
                    pending.joined,
                    pending.outstanding,
                ));
        }
        checked
            .parallels
            .sort_by_key(|parallel| parallel.node().index());
    }
    checkin!(cx; checked_protocols,occurrences,protocol_bindings,protocol_places,regions,site_spans,state_clause_forms,binders,checked_node_keys,dispatch_producer_decisions,equality_producer_data,equality_producer_identities,identities,lowered_clause_keys,lowered_protocol_members,model_correspondence,operation_frames,parameter_spans,semantic_graph,settled_attempts,settled_clauses,settled_templates,source_parameter_nodes,use_captures);
    Ok(())
}

/// The refusal of a clause or attempt that lowering left without a node, an
/// internal fault rather than a silent omission.
pub(super) fn unlowered() -> Vec<SemanticCheckRefusal> {
    vec![SemanticCheckRefusal {
        location: root(Origin::Expression),
        cause: Box::new(CheckCause::InternalFault(Box::new(
            KeyFault::UnkeyableRequirements,
        ))),
    }]
}

pub(super) fn stage_claim_records(cx: &mut Cx<'_>) -> Result<(), Vec<SemanticCheckRefusal>> {
    checkout!(cx; access_views,binders,checked_finite_hyper,checked_hyper,checked_protocols,checked_relations,checked_state_graph_claims,checked_syntheses,checked_temporal,claims,limits,lowered_clause_keys,lowered_finite_hyper,lowered_hyper,lowered_probabilistic,lowered_relations,lowered_rewards,lowered_state_graph,lowered_syntheses,lowered_temporal,lowered_terminals,models,object_nodes,object_types,occurrences,probabilistic_model,protocol_bindings,protocol_places,scope,self_protocols,self_source_owners,semantic_graph,settled_clauses,settled_temporal_keys,site_spans,state_clause_forms,terminals,type_spans,typed_clauses);
    // ADR-012 §13.5, ADR-011 E7: exactly one record per claim site,
    // keyed by the `expression` occurrence recorded at the site's own
    // location (ADR-013 O-07). A claim that cannot be keyed is a fault,
    // never an omission.
    let mut requirements = claims::key_claims(claims, &occurrences, &semantic_graph, &binders)
        .map_err(|fault| {
            vec![SemanticCheckRefusal {
                location: root(Origin::Expression),
                cause: Box::new(CheckCause::InternalFault(Box::new(fault))),
            }]
        })?;
    // FR-146 "Claim extent": the populations each operation's contract
    // clauses range over, which its refinement `Step` records add.
    let mut contract_populations: BTreeMap<
        (filament_exact::EffectiveId, String),
        std::collections::BTreeSet<state_clause::PopulationDomain>,
    > = BTreeMap::new();
    // ... and the populations each clause ranges over, by its node, which
    // a hypothesis adds to every record.
    let mut clause_populations: BTreeMap<
        filament_exact::NodeKey,
        std::collections::BTreeSet<state_clause::PopulationDomain>,
    > = BTreeMap::new();
    // FR-104 "Requirements": one `operation-contract` record per clause,
    // keyed by its `claim` occurrence, and one per frame of an operation
    // a `pre` or `post` clause names, keyed by the frame node's own
    // occurrence.
    let state_clauses = state_clause_forms
        .into_iter()
        .zip(typed_clauses)
        .zip(settled_clauses)
        .enumerate()
        .map(|(index, ((form, typed), lowered))| {
            let clause_key = &lowered_clause_keys[index];
            let location = clause_location(index, &form.name);
            let unkeyable = || {
                vec![SemanticCheckRefusal {
                    location: location.clone(),
                    cause: Box::new(CheckCause::InternalFault(Box::new(
                        KeyFault::UnkeyableRequirements,
                    ))),
                }]
            };
            let claim = occurrences
                .first_origin(clause_key, family::OccurrenceRole::Claim, |at| {
                    *at == location
                })
                .ok_or_else(unkeyable)?;
            let claims = state_clause::ProtocolClauseFamily::requirements(&typed);
            let ranged: Vec<_> = claims
                .iter()
                .filter(|claim| claim.subject == state_clause::ClaimSubject::Clause)
                .flat_map(|claim| claim.populations.iter().cloned())
                .collect();
            if let Some(operation) = &form.operation {
                contract_populations
                    .entry(state_clause::operation_reference(operation))
                    .or_default()
                    .extend(ranged.iter().cloned());
            }
            clause_populations
                .entry(clause_key.clone())
                .or_default()
                .extend(ranged);
            let keyed = state_clause::clause_records(
                &typed,
                &claims,
                &form,
                &lowered,
                clause_key,
                &claim,
                scope.types(),
                limits.nodes(),
                &location,
            )
            .map_err(|refusal| vec![refusal])?;
            for state_clause::KeyedClaim {
                node,
                origin,
                record,
            } in keyed
            {
                match requirements.entry(OccurrenceKey::new(claims::wire(node.clone()), origin)) {
                    std::collections::hash_map::Entry::Vacant(slot) => {
                        slot.insert(record);
                    }
                    // Every clause naming one operation keys the same
                    // frame record; any other collision is a fault.
                    std::collections::hash_map::Entry::Occupied(existing)
                        if node != *clause_key && *existing.get() == record => {}
                    std::collections::hash_map::Entry::Occupied(_) => return Err(unkeyable()),
                }
            }
            let checked = filament_checked::construct::checked_state_clause(
                form.name,
                form.kind,
                form.context,
                form.operation,
                typed.parameters,
                typed.body,
                typed.slots,
                typed.observations,
                clause_key.clone(),
                claim,
                typed.has_result,
                typed.bounds,
            );
            scope.facts.set_state_clause_facts(
                &checked,
                super::source_facts::StateClauseFacts {
                    spans: form.spans,
                    presence_only: form.presence_only_postcondition,
                },
            );
            Ok(checked)
        })
        .collect::<Result<Vec<_>, Vec<SemanticCheckRefusal>>>()?;
    // FR-220: each attempt inside a `parallel` classified as a load, a
    // store, a read-modify-write or local over the places its enclosing
    // `parallel` controls share, with its ordering admitted and, under a
    // weak default, its shape.
    if let Some(views) = access_views {
        let model = crate::model::state::StateModel::from_views(
            views,
            scope.types(),
            crate::model::accounting::ModelNormalizationLimits::default(),
        );
        let mut access_refusals = Vec::new();
        for (index, protocol) in self_protocols.iter().enumerate() {
            let Some(checked_index) = protocol_places.get(index).copied().flatten() else {
                continue;
            };
            let (Some(checked), Some(bound)) = (
                checked_protocols.get(checked_index),
                protocol_bindings.get(checked_index),
            ) else {
                continue;
            };
            let classified = protocol_memory::classify(protocol, checked, bound, |binding| {
                let declaring = binding.operation.declaring().clone();
                let arguments: Vec<(String, filament_exact::EffectiveId)> = binding
                    .operation
                    .declaration()
                    .parameters()
                    .iter()
                    .filter_map(|(name, value_type)| {
                        footprint::parameter_target(value_type).map(|target| (name.clone(), target))
                    })
                    .collect();
                footprint::derive_from(
                    scope.types(),
                    &state_clauses,
                    &model,
                    None,
                    None,
                    footprint::Operation {
                        receiver_type: binding.receiver.clone(),
                        declaring,
                        operation: &binding.operation.declaration(),
                        arguments: &arguments,
                    },
                    &|_| true,
                )
            });
            match classified {
                Ok(accesses) => {
                    if let Some(checked) = checked_protocols.get_mut(index) {
                        checked.set_accesses(accesses);
                    }
                }
                Err(found) => {
                    access_refusals.extend(found.into_iter().map(|(_, refusal)| refusal));
                }
            }
        }
        if !access_refusals.is_empty() {
            return Err(access_refusals);
        }
    }
    // FR-337: each emitted temporal clause's node, its `claim`
    // occurrence and its `over` node; FR-326 "Requirement record": its
    // `temporal-satisfaction` record, keyed by that occurrence.
    if lowered_temporal.len() != checked_temporal.len()
        || lowered_temporal.iter().any(Option::is_none)
    {
        return Err(unlowered());
    }
    if lowered_hyper.len() != checked_hyper.len() {
        return Err(unlowered());
    }
    if lowered_finite_hyper.len() != checked_finite_hyper.len() {
        return Err(unlowered());
    }
    if lowered_relations.len() != checked_relations.len() {
        return Err(unlowered());
    }
    if lowered_state_graph.len() != checked_state_graph_claims.len() {
        return Err(unlowered());
    }
    if lowered_syntheses.len() != checked_syntheses.len() {
        return Err(unlowered());
    }
    let lowered_probabilistic = lowered_probabilistic.ok_or_else(unlowered)?;
    // FR-488 "Outputs": each hyper clause carries its `claim`
    // occurrence, the `clause` of FR-315's `HyperProductIdentity`.
    // The sites no declared form spans (slots, conjunct slots, skipped
    // operations) are located at their conjunct or clause.
    for (index, clause) in checked_hyper.iter().enumerate() {
        use hyper_clause::lowering::{hyper_site, Site};
        for slot in 0..clause.atom_slots().len() {
            type_spans.insert(hyper_site(index, Site::Slot(slot)), clause.span());
        }
        for skipped in 0..clause.align_skip().len() {
            type_spans.insert(hyper_site(index, Site::AlignSkip(skipped)), clause.span());
        }
        for (quantifier, spans) in clause.facts.fairness_spans().iter().enumerate() {
            for (constraint, span) in spans.iter().enumerate() {
                type_spans.insert(
                    hyper_site(index, Site::Fairness(quantifier, constraint)),
                    *span,
                );
            }
        }
        for (part, at) in clause.facts.conjuncts() {
            let (conjunct, facts, make): (_, _, fn(usize, usize) -> Site) = match part {
                hyper_clause::MatchPart::Universal => (
                    clause.mu_universal().get(at),
                    clause.facts.mu_universal().get(at),
                    Site::UniversalSlot,
                ),
                hyper_clause::MatchPart::Existential => (
                    clause.mu_existential().get(at),
                    clause.facts.mu_existential().get(at),
                    Site::ExistentialSlot,
                ),
            };
            let (Some(conjunct), Some(facts)) = (conjunct, facts) else {
                continue;
            };
            for slot in 0..conjunct.slots().len() {
                type_spans.insert(hyper_site(index, make(at, slot)), facts.span());
            }
        }
    }
    for (finite_index, clause) in checked_finite_hyper.iter().enumerate() {
        use hyper_clause::lowering::{hyper_site, Site};
        let index = checked_hyper.len() + finite_index;
        type_spans.insert(hyper_site(index, Site::Claim), clause.span());
        type_spans.insert(hyper_site(index, Site::FiniteDomain), clause.span());
        site_spans.insert(
            format!("finite hyper {} body", clause.name()),
            clause.body_spans().clone(),
        );
        for slot in 0..clause.body_parameters().len() {
            type_spans.insert(hyper_site(index, Site::FiniteSlot(slot)), clause.span());
        }
    }
    for (index, relation) in checked_relations.iter().enumerate() {
        type_spans.insert(
            hyper_clause::lowering::hyper_site(
                index,
                hyper_clause::lowering::Site::Relation(index),
            ),
            relation.span(),
        );
        type_spans.insert(
            hyper_clause::lowering::hyper_site(
                index,
                hyper_clause::lowering::Site::RelationBody(index),
            ),
            relation.span(),
        );
        site_spans.insert(
            format!("relation {} body", relation.name.as_str()),
            relation.facts.body_spans().clone(),
        );
        for execution in 0..relation.executions.len() {
            type_spans.insert(
                hyper_clause::lowering::hyper_site(
                    index,
                    hyper_clause::lowering::Site::RelationExecution(index, execution),
                ),
                relation.span(),
            );
        }
    }
    // FR-411: each terminal node's `claim` occurrence, the key a reader of
    // the emitted package finds the declaration's node by.
    for (index, (model, package), key) in &lowered_terminals {
        let location = lowering::terminal_location(*index, lowering::TerminalSite::Claim);
        let claim = occurrences
            .first_origin(key, family::OccurrenceRole::Claim, |at| *at == location)
            .ok_or_else(|| {
                vec![SemanticCheckRefusal {
                    location: location.clone(),
                    cause: Box::new(CheckCause::InternalFault(Box::new(
                        KeyFault::UnkeyableRequirements,
                    ))),
                }]
            })?;
        if let Some(checked) = terminals
            .iter_mut()
            .find(|checked| checked.model == *model && checked.package == *package)
        {
            checked.occurrence = Some(OccurrenceKey::new(claims::wire(key.clone()), claim.clone()));
        }
    }
    let hyper_nodes = checked_hyper
        .into_iter()
        .zip(&lowered_hyper)
        .enumerate()
        .map(|(index, (checked, lowered))| {
            let location =
                hyper_clause::lowering::hyper_location(index, hyper_clause::lowering::Site::Claim);
            let claim = occurrences
                .first_origin(&lowered.key, family::OccurrenceRole::Claim, |at| {
                    *at == location
                })
                .ok_or_else(|| {
                    vec![SemanticCheckRefusal {
                        location: location.clone(),
                        cause: Box::new(CheckCause::InternalFault(Box::new(
                            KeyFault::UnkeyableRequirements,
                        ))),
                    }]
                })?;
            Ok(checked.publish(Some(OccurrenceKey::new(
                claims::wire(lowered.key.clone()),
                claim,
            ))))
        })
        .collect::<Result<Vec<_>, Vec<SemanticCheckRefusal>>>()?;
    let (hyper_nodes, hyper_clause_facts): (Vec<_>, Vec<_>) = hyper_nodes.into_iter().unzip();
    let finite_hyper_nodes = checked_finite_hyper
        .into_iter()
        .zip(&lowered_finite_hyper)
        .enumerate()
        .map(|(finite_index, (checked, lowered))| {
            let location = hyper_clause::lowering::hyper_location(
                hyper_nodes.len() + finite_index,
                hyper_clause::lowering::Site::Claim,
            );
            let claim = occurrences
                .first_origin(&lowered.key, family::OccurrenceRole::Claim, |at| {
                    *at == location
                })
                .ok_or_else(|| {
                    vec![SemanticCheckRefusal {
                        location: location.clone(),
                        cause: Box::new(CheckCause::InternalFault(Box::new(
                            KeyFault::UnkeyableRequirements,
                        ))),
                    }]
                })?;
            Ok(checked.assembled_at(
                lowered.key.clone(),
                OccurrenceKey::new(claims::wire(lowered.key.clone()), claim),
            ))
        })
        .collect::<Result<Vec<_>, Vec<SemanticCheckRefusal>>>()?;
    // FR-410 "Outputs": each state-graph claim carries its `claim`
    // occurrence; FR-165 "Requirement record": its
    // `temporal-satisfaction` record, keyed by that occurrence.
    let mut state_graph_nodes = Vec::with_capacity(checked_state_graph_claims.len());
    for (index, (checked, lowered)) in checked_state_graph_claims
        .into_iter()
        .zip(&lowered_state_graph)
        .enumerate()
    {
        let location =
            state_graph_claim::state_graph_location(index, state_graph_claim::Site::Claim);
        let unkeyable = || {
            vec![SemanticCheckRefusal {
                location: location.clone(),
                cause: Box::new(CheckCause::InternalFault(Box::new(
                    KeyFault::UnkeyableRequirements,
                ))),
            }]
        };
        let claim = occurrences
            .first_origin(&lowered.key, family::OccurrenceRole::Claim, |at| {
                *at == location
            })
            .ok_or_else(unkeyable)?;
        let (from, target) = state_graph_claim::node_predicates(checked.form());
        let objects: std::collections::BTreeSet<_> = from
            .into_iter()
            .chain([target])
            .filter_map(filament_checked::model::state_graph::CheckedStatePredicate::body)
            .flat_map(references::body_objects)
            .collect();
        let record = claims::RequirementRecord::unguarded(
            state_graph_claim::state_graph_requirements(
                checked.claim(),
                claims::wire(lowered.key.clone()),
            ),
            ValueType::Boolean,
            claims::wire(lowered.boolean.clone()),
            references::ModelReferences::new(objects, [], None),
        );
        match requirements.entry(OccurrenceKey::new(
            claims::wire(lowered.key.clone()),
            claim.clone(),
        )) {
            std::collections::hash_map::Entry::Vacant(slot) => {
                slot.insert(record);
            }
            std::collections::hash_map::Entry::Occupied(_) => return Err(unkeyable()),
        }
        state_graph_nodes
            .push(checked.publish(OccurrenceKey::new(claims::wire(lowered.key.clone()), claim)));
    }
    let (state_graph_nodes, state_graph_claim_facts): (Vec<_>, Vec<_>) =
        state_graph_nodes.into_iter().unzip();
    // FR-498 "Outputs": each probabilistic claim carries its node's one
    // `claim` occurrence.
    let mut probabilistic_model = probabilistic_model;
    for (reward, function) in probabilistic_model
        .rewards_mut()
        .iter_mut()
        .zip(lowered_rewards)
    {
        reward.set_function(function);
    }
    for (claim, (key, over_node, statement)) in probabilistic_model
        .claims_mut()
        .iter_mut()
        .zip(lowered_probabilistic)
    {
        let location = claim.declaration_location();
        let origin = occurrences
            .first_origin(&key, family::OccurrenceRole::Claim, |at| *at == location)
            .ok_or_else(|| {
                vec![SemanticCheckRefusal {
                    location: location.clone(),
                    cause: Box::new(CheckCause::InternalFault(Box::new(
                        KeyFault::UnkeyableRequirements,
                    ))),
                }]
            })?;
        claim.occurrence = Some(OccurrenceKey::new(claims::wire(key), origin));
        if let Some(over) = &mut claim.over {
            over.node = over_node;
        }
        claim.statement = Some(statement);
    }
    let lowered_temporal = lowered_temporal
        .into_iter()
        .collect::<Option<Vec<_>>>()
        .ok_or_else(unlowered)?;
    let settled_temporal_keys = settled_temporal_keys.ok_or_else(unlowered)?;
    let temporal_clauses = checked_temporal
        .into_iter()
        .zip(lowered_temporal)
        .zip(settled_temporal_keys)
        .map(
            |(((index, (checked, facts), conditions), lowered), temporal_key)| {
                let location = lowering::temporal_location(index, lowering::TemporalSite::Claim);
                let unkeyable = || {
                    vec![SemanticCheckRefusal {
                        location: location.clone(),
                        cause: Box::new(CheckCause::InternalFault(Box::new(
                            KeyFault::UnkeyableRequirements,
                        ))),
                    }]
                };
                let claim = occurrences
                    .first_origin(&temporal_key, family::OccurrenceRole::Claim, |at| {
                        *at == location
                    })
                    .ok_or_else(unkeyable)?;
                let named_scope =
                    NamedScope::of(&models, &scope, self_source_owners.get(checked.name()));
                let objects: std::collections::BTreeSet<_> = conditions
                    .all()
                    .flat_map(|condition| references::body_objects(condition.body.root()))
                    .collect();
                // FR-391 "Requirements": every unbounded population a `holds`
                // atom names is a domain of the clause's record.
                let named_keys = {
                    let mut domains = std::collections::BTreeSet::new();
                    for condition in conditions.all() {
                        domains.extend(
                            state_clause::named_domains(condition.body.root(), &named_scope)
                                .into_iter()
                                .map(|(domain, _)| domain)
                                .filter(|domain| domain.maximum.is_none()),
                        );
                    }
                    domains
                        .into_iter()
                        .map(|domain| population_domain_key(&object_types, &object_nodes, domain))
                        .collect::<Result<Vec<_>, _>>()
                };
                for claimed in [checked.claim().clone()] {
                    let extent = claimed
                        .populations()
                        .iter()
                        .map(|domain| {
                            population_domain_key(
                                &object_types,
                                &object_nodes,
                                temporal_clause::view::fsl_population(domain),
                            )
                        })
                        .collect::<Result<Vec<_>, _>>()
                        .and_then(|populations| {
                            temporal_clause::claim_requirements(
                                &claimed,
                                facts.unsupported_punctual(),
                                claims::wire(temporal_key.clone()),
                                &lowered
                                    .parameters
                                    .iter()
                                    .cloned()
                                    .map(claims::wire)
                                    .collect::<Vec<_>>(),
                                &populations,
                                named_keys.as_ref().map_err(Clone::clone)?,
                            )
                        })
                        .map_err(|fault| {
                            vec![SemanticCheckRefusal {
                                location: location.clone(),
                                cause: Box::new(CheckCause::InternalFault(Box::new(
                                    KeyFault::StageFault(fault),
                                ))),
                            }]
                        })?;
                    // FR-243: a clause over a timed subject, `dense` or
                    // `tick`, is EN-6's item.
                    let record = claims::RequirementRecord::unguarded(
                        if facts.timed() {
                            extent.over_timed()
                        } else {
                            extent
                        },
                        ValueType::Boolean,
                        claims::wire(lowered.boolean.clone()),
                        references::ModelReferences::new(objects.clone(), [], None),
                    );
                    match requirements.entry(OccurrenceKey::new(
                        claims::wire(temporal_key.clone()),
                        claim.clone(),
                    )) {
                        std::collections::hash_map::Entry::Vacant(slot) => {
                            slot.insert(record);
                        }
                        std::collections::hash_map::Entry::Occupied(_) => return Err(unkeyable()),
                    }
                }
                let capture_parameters = lowered
                    .parameters
                    .iter()
                    .skip(1 + usize::from(checked.trigger().is_some()))
                    .cloned()
                    .collect();
                let node = filament_checked::construct::checked_temporal_clause_node(
                    checked,
                    temporal_key,
                    claim,
                    lowered.over,
                    lowered.formula_nodes,
                    conditions
                        .holds
                        .into_iter()
                        .map(|(atom, condition)| (atom, (condition.body, condition.slots)))
                        .collect(),
                    conditions
                        .aggregates
                        .into_iter()
                        .map(|(atom, aggregate)| {
                            (
                                atom,
                                filament_checked::construct::checked_aggregate_conditions(
                                    aggregate
                                        .value
                                        .map(|condition| (condition.body, condition.slots)),
                                    aggregate
                                        .filter
                                        .map(|condition| (condition.body, condition.slots)),
                                    aggregate
                                        .predicate
                                        .map(|condition| (condition.body, condition.slots)),
                                    (aggregate.threshold.body, aggregate.threshold.slots),
                                ),
                            )
                        })
                        .collect(),
                    conditions
                        .guard
                        .map(|condition| (condition.body, condition.slots)),
                    conditions
                        .captures
                        .into_iter()
                        .map(|condition| (condition.body, condition.slots))
                        .collect(),
                );
                Ok((node, facts.with_capture_parameters(capture_parameters)))
            },
        )
        .collect::<Result<Vec<_>, Vec<SemanticCheckRefusal>>>()?;
    let (temporal_clauses, temporal_clause_facts): (Vec<_>, Vec<_>) =
        temporal_clauses.into_iter().unzip();
    checkin!(cx; binders,checked_protocols,checked_relations,checked_syntheses,limits,lowered_clause_keys,lowered_finite_hyper,lowered_hyper,lowered_relations,lowered_state_graph,lowered_syntheses,lowered_terminals,models,object_nodes,object_types,occurrences,probabilistic_model,protocol_bindings,protocol_places,scope,self_protocols,self_source_owners,semantic_graph,site_spans,terminals,type_spans,clause_populations,contract_populations,finite_hyper_nodes,hyper_clause_facts,hyper_nodes,requirements,state_clauses,state_graph_claim_facts,state_graph_nodes,temporal_clauses,temporal_clause_facts);
    Ok(())
}

pub(super) fn stage_hybrid_and_requirement_records(
    cx: &mut Cx<'_>,
) -> Result<(), Vec<SemanticCheckRefusal>> {
    checkout!(cx; attempt_locations,checked_hybrid_claim_list,checked_hybrid_models,checked_protocols,clause_populations,contract_populations,limits,lowered_clause_keys,lowered_hybrid_claims,models,object_nodes,object_types,occurrences,protocol_bindings,refinement_booleans,refinements,requirements,scope,self_hybrid_claims,self_protocols,self_time_sources,settled_attempts,settled_templates,state_clauses,template_locations);
    // FR-447 "The provider request": one `temporal-satisfaction` record
    // per checked hybrid claim, keyed by the claim's `claim` occurrence,
    // carrying the hybrid-dynamics requirement every hybrid claim has
    // (every checked hybrid model has a `Hybrid` variable).
    let mut hybrid_claim_sites = Vec::with_capacity(lowered_hybrid_claims.len());
    for (index, lowered) in lowered_hybrid_claims {
        let location = lowering::hybrid_location(lowering::HybridSite::Claim(index));
        let unkeyable = || {
            vec![SemanticCheckRefusal {
                location: location.clone(),
                cause: Box::new(CheckCause::InternalFault(Box::new(
                    KeyFault::UnkeyableRequirements,
                ))),
            }]
        };
        let claim = occurrences
            .first_origin(&lowered.key, family::OccurrenceRole::Claim, |at| {
                *at == location
            })
            .ok_or_else(unkeyable)?;
        let checked_claim = checked_hybrid_claim_list.get(index).ok_or_else(unkeyable)?;
        let declared = self_hybrid_claims.get(index).ok_or_else(unkeyable)?;
        hybrid_claim_sites.push(ClauseSite {
            identity: lowered.key.clone(),
            claim: claim.clone(),
            name: declared.form.name.name.clone(),
            span: declared.span,
        });
        let bounded = checked_claim.horizon.is_some();
        // The class S3 recorded for each variable; the request label is
        // read from it, never classified again (FR-250).
        let hybrid_dynamics = checked_hybrid_models
            .get(checked_claim.model.get())
            .ok_or_else(unkeyable)?
            .variables
            .iter()
            .any(|variable| variable.class == hybrid::VariableClass::Hybrid);
        let mut domains = std::collections::BTreeMap::new();
        if !bounded {
            domains.insert(
                filament_semantic_value::bound::DomainKey::Node {
                    node: claims::wire(lowered.key.clone()),
                    path: Vec::new(),
                },
                fsl_foundation::bound::DomainKind::InfiniteTrace,
            );
        }
        let requirement = crate::family::Requirements::new(
            filament_checked::model::capability::Capability::TemporalSatisfaction,
            crate::family::ClaimExtent::from_domains(domains),
        );
        let record = claims::RequirementRecord::unguarded(
            if hybrid_dynamics {
                requirement.with_hybrid_dynamics()
            } else {
                requirement
            },
            ValueType::Boolean,
            claims::wire(lowered.boolean),
            references::ModelReferences::new(Default::default(), [], None),
        );
        match requirements.entry(OccurrenceKey::new(claims::wire(lowered.key), claim.clone())) {
            std::collections::hash_map::Entry::Vacant(slot) => {
                slot.insert(record);
            }
            std::collections::hash_map::Entry::Occupied(_) => return Err(unkeyable()),
        }
    }
    // FR-144 "Requirement record and request": one `temporal-satisfaction`
    // record per refinement the package emits, keyed by the `declaration`
    // occurrence of its V2 node (FSpec FR-375), with the TP-5 form. A
    // refinement the V2 slice does not emit is refused below unless a
    // test asked for its package unwritten, and then has no node to key.
    for checked in &mut refinements {
        if !checked.v2_emittable() {
            continue;
        }
        let location = root(Origin::TypeDeclaration {
            name: refinement_origin(checked.name()),
        });
        let unkeyable = || {
            vec![SemanticCheckRefusal {
                location: location.clone(),
                cause: Box::new(CheckCause::InternalFault(Box::new(
                    KeyFault::UnkeyableRequirements,
                ))),
            }]
        };
        let emission = checked.v2_emission().map_err(|_| unkeyable())?;
        let node = claims::wire(emission.identity.clone());
        let boolean = refinement_booleans
            .get(checked.name())
            .cloned()
            .ok_or_else(unkeyable)?;
        let occurrence = OccurrenceKey::new(
            node.clone(),
            filament_exact::Origin::new(filament_exact::Role::new("declaration"), 0),
        );
        // FR-430: a refinement whose concrete model is `time dense` is
        // EN-6's item. EN-6's refinement product reads only a dense
        // concrete subject, so a `tick` refinement is not marked and
        // goes to the explicit-state engines.
        let concrete = models.iter().find(|model| {
            model.alias() == Some(checked.concrete_model())
                && model.selection() == checked.concrete_model_selection()
        });
        let dense = self_time_sources.iter().any(|source| {
            concrete.is_some_and(|model| source.times(model))
                && source.source == TimeSourceKind::Dense
        });
        let wanted = checked.requirements(node);
        let record = claims::RequirementRecord::unguarded(
            if dense { wanted.over_timed() } else { wanted },
            ValueType::Boolean,
            claims::wire(boolean.clone()),
            references::ModelReferences::new(Default::default(), [], None),
        );
        // Two refinements of one meaning share one node and so one
        // record; S4 refuses the pair naming both (FR-375).
        match requirements.entry(occurrence.clone()) {
            std::collections::hash_map::Entry::Vacant(slot) => {
                slot.insert(record);
            }
            std::collections::hash_map::Entry::Occupied(slot) if *slot.get() == record => {}
            std::collections::hash_map::Entry::Occupied(_) => return Err(unkeyable()),
        }
        checked.requirement = Some(occurrence);
        // FR-146: the per-step simulation records beside it, each keyed
        // by its O-07 `generated` occurrence at the refinement node.
        let object_node = |object: filament_exact::EffectiveId| {
            object_node_of(&object_types, &object_nodes, object)
        };
        let inputs = step_simulation::ExtentInputs {
            node: emission.identity,
            boolean,
            contracts: &contract_populations,
            clauses: &clause_populations,
            object_node: &object_node,
            types: scope.types(),
            position_limit: limits.nodes(),
            location: &location,
        };
        let written = step_simulation::simulation_records(checked, &state_clauses, &inputs)
            .map_err(|refusal| vec![refusal])?;
        let mut entries = Vec::with_capacity(written.len());
        for (entry, record) in written {
            match requirements.entry(entry.occurrence().clone()) {
                std::collections::hash_map::Entry::Vacant(slot) => {
                    slot.insert(record);
                }
                std::collections::hash_map::Entry::Occupied(slot) if *slot.get() == record => {}
                std::collections::hash_map::Entry::Occupied(_) => return Err(unkeyable()),
            }
            entries.push(entry);
        }
        checked.simulations = entries;
    }
    // FR-114 "Requirements": one `operation-contract` record
    // per attempt's frame, keyed by the frame node's own occurrence,
    // computed by the same `state_clause::frame_record` a `pre`/`post`
    // clause's frame claim uses (SR-770 FND-003), so an attempt and a
    // clause naming one operation always build equal records and the
    // dedup below keeps one (FR-104-AC-5's rule extended to attempts,
    // FR-114-AC-1: "exactly one operation-contract record for the
    // frame"). FR-114 "Outputs": each attempt, fully checked -- its
    // operation's anchor and frame node identity, and each `contracts`
    // entry's own checked state-clause identity.
    for (((bindings, lowered), locations), checked) in protocol_bindings
        .iter()
        .zip(&settled_attempts)
        .zip(&attempt_locations)
        .zip(checked_protocols.iter_mut())
    {
        let mut attempts = Vec::with_capacity(bindings.len());
        let mut recommendations = Vec::new();
        for ((bound, lowered_attempt), location) in bindings.iter().zip(lowered).zip(locations) {
            let unkeyable = || {
                vec![SemanticCheckRefusal {
                    location: location.clone(),
                    cause: Box::new(CheckCause::InternalFault(Box::new(
                        KeyFault::UnkeyableRequirements,
                    ))),
                }]
            };
            let lowering::OperationBinding {
                anchor,
                frame,
                frame_origin,
            } = lowered_attempt.binding.clone();
            let populations: Vec<(state_clause::PopulationDomain, filament_exact::NodeKey)> = bound
                .frame_population
                .clone()
                .zip(lowered_attempt.population_object.clone())
                .into_iter()
                .collect();
            let record = state_clause::frame_record(
                &bound.operation,
                frame.clone(),
                &populations,
                lowered_attempt.boolean.clone(),
                scope.types(),
                limits.nodes(),
                location,
            )
            .map_err(|refusal| vec![refusal])?;
            match requirements.entry(OccurrenceKey::new(
                claims::wire(frame.clone()),
                frame_origin,
            )) {
                std::collections::hash_map::Entry::Vacant(slot) => {
                    slot.insert(record);
                }
                std::collections::hash_map::Entry::Occupied(existing)
                    if *existing.get() == record => {}
                std::collections::hash_map::Entry::Occupied(_) => return Err(unkeyable()),
            }
            let contracts = bound
                .contracts
                .iter()
                .map(|&index| lowered_clause_keys.get(index).cloned())
                .collect::<Option<Vec<_>>>()
                .ok_or_else(unkeyable)?;
            let form = self_protocols
                .iter()
                .find(|protocol| protocol.name.name == checked.name)
                .and_then(|protocol| {
                    protocol
                        .attempts
                        .iter()
                        .find(|form| form.declaration == bound.declaration && form.recommendation)
                });
            if let Some(form) = form {
                recommendations.push(filament_checked::construct::checked_recommendation(
                    bound.declaration,
                    form.role.name.clone(),
                    bound.operation.clone(),
                    bound.receiver.clone(),
                    anchor,
                    contracts,
                ));
                continue;
            }
            attempts.push(filament_checked::construct::checked_attempt(
                bound.declaration,
                bound.operation.clone(),
                bound.receiver.clone(),
                anchor,
                frame,
                contracts,
            ));
        }
        checked.attempts = attempts;
        checked.recommendations = recommendations;
    }
    // FR-381 "Compensation registration": each template bound to its
    // operation's one anchor and frame node, with the one frame record
    // FR-114 keys at the frame (equal for every attempt, clause and
    // template naming the operation, so the entry is kept once).
    for ((checked, lowered), locations) in checked_protocols
        .iter_mut()
        .zip(&settled_templates)
        .zip(&template_locations)
    {
        let mut bindings = Vec::with_capacity(lowered.len());
        for ((template, lowered_template), location) in checked
            .obligations
            .compensations()
            .iter()
            .zip(lowered)
            .zip(locations)
        {
            let lowering::OperationBinding {
                anchor,
                frame,
                frame_origin,
            } = lowered_template.binding.clone();
            let populations: Vec<(state_clause::PopulationDomain, filament_exact::NodeKey)> =
                template
                    .frame_population()
                    .map(state_clause::PopulationDomain::of_provider)
                    .zip(lowered_template.population_object.clone())
                    .into_iter()
                    .collect();
            let record = state_clause::frame_record(
                &template.operation(),
                frame.clone(),
                &populations,
                lowered_template.boolean.clone(),
                scope.types(),
                limits.nodes(),
                location,
            )
            .map_err(|refusal| vec![refusal])?;
            match requirements.entry(OccurrenceKey::new(
                claims::wire(frame.clone()),
                frame_origin,
            )) {
                std::collections::hash_map::Entry::Vacant(slot) => {
                    slot.insert(record);
                }
                std::collections::hash_map::Entry::Occupied(existing)
                    if *existing.get() == record => {}
                std::collections::hash_map::Entry::Occupied(_) => {
                    return Err(vec![SemanticCheckRefusal {
                        location: location.clone(),
                        cause: Box::new(CheckCause::InternalFault(Box::new(
                            KeyFault::UnkeyableRequirements,
                        ))),
                    }]);
                }
            }
            bindings.push(filament_checked::construct::checked_operation_nodes(
                anchor, frame,
            ));
        }
        checked.compensation_operations = bindings;
    }
    checkin!(cx; attempt_locations,checked_hybrid_claim_list,checked_hybrid_models,checked_protocols,clause_populations,contract_populations,limits,lowered_clause_keys,models,object_nodes,object_types,occurrences,protocol_bindings,refinement_booleans,refinements,requirements,scope,self_hybrid_claims,self_protocols,self_time_sources,settled_attempts,settled_templates,state_clauses,template_locations,hybrid_claim_sites);
    Ok(())
}

pub(super) fn stage_assemble_graph(
    cx: &mut Cx<'_>,
) -> Result<FslCheckedGraph, Vec<SemanticCheckRefusal>> {
    checkout!(cx; checked_hybrid_claim_list,checked_hybrid_models,checked_hybrid_syntheses,checked_node_keys,checked_protocols,checked_relations,checked_syntheses,checked_task_sets,clause_declaration_spans,contract_diagnostics,contract_meter,declaration_keys,dispatch_producer_decisions,dispatch_tables,drafts,embedding,equality_producer_data,equality_producer_identities,evaluation_units,extension_definitions,extension_selections,finite_hyper_nodes,form_spans,function_check_modes,function_formed,header_layers,hybrid_claim_sites,hyper_clause_facts,hyper_nodes,identities,limits,lowered_protocol_members,lowered_relations,lowered_syntheses,model_correspondence,model_names,model_non_owners,model_objects,model_owners,model_populations,model_root_locations,model_roots,model_selections,models,object_nodes,object_types,occurrences,operation_bodies,operation_clauses,operation_effects,operation_frames,owner_types,package_name,parameter_spans,population_bounds,population_keys,predicate_names,probabilistic_model,protocol_bindings,protocol_check_refusals,protocol_places,protocol_population_types,refinements,regions,requirements,reward_evaluator,scope,self_abstractions,self_compositions,self_emit_unwritten_refinements,self_emit_unwritten_timed_members,self_function_sources,self_guarantees,self_inductions,self_profile_selections,self_protocols,self_refinements,self_selected_exact_identity_rows,self_selected_tuple_declaration_rows,self_selected_views,self_source_owners,self_sources,self_time_sources,self_unit_alias_names,self_verification_plans,semantic_graph,site_spans,source,source_object_identity_fields,source_packages,source_parameter_nodes,state_clauses,state_graph_claim_facts,state_graph_nodes,synthesized_spans,temporal_clauses,temporal_clause_facts,temporal_subject_aliases,terminals,time_units,timed_models,type_invariants,type_nodes,type_spans,unit_refusals,use_captures);
    let state_clause_facts = scope.facts.take_state_clause_facts();
    let operation_clause_facts = scope.facts.take_operation_clause_facts();
    let functions = CheckedFunctions::new(
        drafts
            .into_iter()
            .zip(identities)
            .zip(function_formed)
            .filter_map(|(((signature, body, _), identity), formed_units)| {
                let function = super::checked_function(
                    &signature,
                    identity?,
                    body.body,
                    body.slots,
                    formed_units,
                );
                Some((signature, function))
            })
            .collect(),
    );
    let mut unwritten = Vec::new();
    if !self_emit_unwritten_refinements {
        unwritten.extend(self_refinements.iter().filter_map(|declaration| {
            // FR-136-AC-12: a subject without exactly one state machine is
            // refused by name before the generic not-emitted refusal. S3
            // checked every declaration (an unchecked one refused above
            // and returned), so a declaration with no checked refinement
            // is a broken invariant, never a silent not-emitted.
            let Some(checked) = refinements
                .iter()
                .find(|checked| checked.name() == declaration.form.name.name)
            else {
                return Some(SemanticCheckRefusal {
                    location: Location::root(Origin::Expression),
                    cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
                        filament_semantic_value::catalog::InternalFault::new(
                            "S3",
                            "refinement-declaration-checked",
                        ),
                    )))),
                });
            };
            (!checked.v2_emittable()).then(|| {
                refinement::not_emitted(declaration.form.name.name.clone(), declaration.form.span)
            })
            // `None` means this checked declaration is included by the
            // current V2 emission slice.
        }));
    }
    if !self_emit_unwritten_timed_members {
        unwritten.extend(timed_models.iter().filter_map(timed_model::not_emitted));
    }
    if !unwritten.is_empty() {
        return Err(unwritten);
    }
    let published_timed: (Vec<_>, Vec<_>) = timed_models
        .into_iter()
        .map(timed_model::TimedModelDraft::publish)
        .unzip();
    let protocol_classes = self_protocols
        .iter()
        .enumerate()
        .filter_map(|(source_index, form)| {
            let checked_index = protocol_places.get(source_index).copied().flatten()?;
            Some((
                form,
                protocol_bindings.get(checked_index)?,
                checked_protocols.get(checked_index)?,
            ))
        })
        .map(|(form, attempts, checked)| {
            let mut classes =
                refinement::ProtocolClasses::of(form, checked, attempts, scope.types());
            if let Some(keys) = lowered_protocol_members
                .iter()
                .find(|(name, _)| *name == &form.name.name)
                .map(|(_, keys)| keys)
            {
                let mut binder_type_nodes = BTreeMap::new();
                for binder in &keys.binders {
                    if let Some(introducing) = binder.introducing() {
                        binder_type_nodes
                            .entry(introducing)
                            .or_insert_with(Vec::new)
                            .push(binder.semantic_type().clone());
                    }
                }
                classes.binder_type_nodes = Some(binder_type_nodes);
                classes.trigger_type_nodes = match &form.activation {
                    fsl_forms::ActivationForm::Each { parameter, .. } => Some(
                        keys.binders
                            .iter()
                            .filter(|binder| binder.name() == parameter.name.name)
                            .map(|binder| binder.semantic_type().clone())
                            .collect(),
                    ),
                    fsl_forms::ActivationForm::Origin => None,
                };
            }
            (
                form.name.name.clone(),
                refinement::ImportedProtocolClasses {
                    classes,
                    model_selections: checked
                        .roles
                        .iter()
                        .filter_map(|role| role.model_selection().map(str::to_owned))
                        .collect(),
                    object_types: checked
                        .roles
                        .iter()
                        .filter_map(|role| role.context().cloned())
                        .collect(),
                },
            )
        })
        .collect();
    let mut dependency_references = Vec::new();
    for pending in contract_diagnostics.take_dependency_references() {
        let referring_declaration = match &pending.site.origin {
            Origin::Body { function, .. } | Origin::Measure { function, .. } => function.clone(),
            Origin::StateClause { clause, .. } => clause.clone(),
            Origin::TypeDeclaration { name } => {
                if let Some(index) = temporal_declaration_index(name) {
                    let Some(temporal) = temporal_clauses.get(index) else {
                        continue;
                    };
                    temporal.clause().name().to_owned()
                } else {
                    name.clone()
                }
            }
            Origin::ProtocolAttempt { protocol, .. } => {
                let Some(protocol) = self_protocols.get(*protocol) else {
                    continue;
                };
                protocol.name.name.clone()
            }
            Origin::ModelOperationClause { operation, .. } => operation.clone(),
            Origin::Expression => continue,
        };
        let Some(source_region) = regions.region(&pending.site) else {
            // A compiler-synthesized expression has no authored source
            // occurrence and therefore is not a static reference row.
            continue;
        };
        let source = source_region.source().clone();
        let (target, library) = match pending.target {
            PendingDependencyTarget::LocalFunction(index) => (
                functions
                    .get(index)
                    .map(|(_, function)| function.identity().clone()),
                None,
            ),
            PendingDependencyTarget::Imported { library, target } => (Some(target), Some(library)),
        };
        let Some(target) = target else {
            continue;
        };
        dependency_references.push(CheckedDependencyReference {
            source,
            referring_declaration,
            kind: CheckedDependencyKind::PredicateCall,
            site: CheckedDependencySite::Expression(pending.site),
            name: pending.name,
            target,
            library,
        });
    }
    for (source_index, form) in self_protocols.iter().enumerate() {
        let Some(checked_index) = protocol_places.get(source_index).copied().flatten() else {
            continue;
        };
        let Some(checked) = checked_protocols.get(checked_index) else {
            continue;
        };
        let source_owner = self_source_owners
            .get(&form.name.name)
            .unwrap_or(&source)
            .clone();
        for attempt in &form.attempts {
            let Some(checked_attempt) = checked
                .attempts
                .iter()
                .find(|entry| entry.declaration() == attempt.declaration)
            else {
                continue;
            };
            for (contract, target) in attempt.contracts.iter().zip(checked_attempt.contracts()) {
                dependency_references.push(CheckedDependencyReference {
                    source: source_owner.clone(),
                    referring_declaration: form.name.name.clone(),
                    kind: CheckedDependencyKind::OperationContract,
                    site: CheckedDependencySite::OperationContract(contract.span),
                    name: contract.name.clone(),
                    target: target.clone(),
                    library: None,
                });
            }
        }
        for requirement in &form.requirements {
            let target = checked.requirements.iter().find_map(|bound| {
                temporal_clauses
                    .get(bound.temporal())
                    .filter(|temporal| temporal.clause().name() == requirement.temporal.name)
                    .map(|temporal| temporal.identity().clone())
            });
            if let Some(target) = target {
                dependency_references.push(CheckedDependencyReference {
                    source: source_owner.clone(),
                    referring_declaration: form.name.name.clone(),
                    kind: CheckedDependencyKind::TemporalObligation,
                    site: CheckedDependencySite::TemporalRequirement(requirement.temporal.span),
                    name: requirement.temporal.name.clone(),
                    target,
                    library: None,
                });
            }
        }
    }
    dependency_references.sort_by(|left, right| {
        let source_span = |reference: &CheckedDependencyReference| match &reference.site {
            CheckedDependencySite::Expression(location) => regions
                .region(location)
                .map_or((u64::MAX, u64::MAX), |region| {
                    (region.start(), region.end())
                }),
            CheckedDependencySite::OperationContract(span)
            | CheckedDependencySite::TemporalRequirement(span) => (
                u64::try_from(span.start).unwrap_or(u64::MAX),
                u64::try_from(span.end).unwrap_or(u64::MAX),
            ),
        };
        left.source
            .cmp(&right.source)
            .then_with(|| source_span(left).cmp(&source_span(right)))
            .then_with(|| left.referring_declaration.cmp(&right.referring_declaration))
            .then_with(|| left.kind.cmp(&right.kind))
            .then_with(|| left.name.cmp(&right.name))
            .then_with(|| left.target.cmp(&right.target))
    });
    dependency_references.dedup();
    if !protocol_check_refusals.is_empty() || !unit_refusals.is_empty() {
        // A continuation graph may retain clean siblings beside a
        // refusal. It must not publish a partial package reference set.
        dependency_references.clear();
    }
    // FSL FR-246-AC-4: one `schedulability` requirement record per
    // checked task-set claim, keyed by the claim's `claim` occurrence. A
    // claim of a refused task set has no node and writes none.
    for claim in checked_task_sets.claims() {
        let Some(occurrence) = task_set::schedule_claim_occurrence(claim) else {
            continue;
        };
        let unkeyable = || {
            vec![SemanticCheckRefusal {
                location: root(Origin::Expression),
                cause: Box::new(CheckCause::InternalFault(Box::new(
                    KeyFault::UnkeyableRequirements,
                ))),
            }]
        };
        let boolean = builtin_boolean_type_key(&package_name).map_err(|_| unkeyable())?;
        let mut claim_requirements = task_set::schedule_claim_requirements(claim);
        if matches!(
            claim.claim(),
            filament_checked::model::task::ScheduleClaim::Schedulable(_)
        ) && checked_task_sets
            .releases()
            .any(|release| release.task_set() == claim.task_set())
        {
            claim_requirements = claim_requirements.for_task_product();
        }
        let record =
            claims::RequirementRecord::model_claim(claim_requirements, claims::wire(boolean));
        match requirements.entry(occurrence) {
            std::collections::hash_map::Entry::Vacant(slot) => {
                slot.insert(record);
            }
            std::collections::hash_map::Entry::Occupied(_) => return Err(unkeyable()),
        }
    }
    let verification_plan_domain_keys = self_verification_plans
        .iter()
        .map(|plan| {
            // FR-480-AC-21: a domain `N::T` is the `T` of the package the
            // plan's own unit binds `N` to.
            let unit = self_source_owners.get(&plan.name.name);
            plan.steps
                .iter()
                .map(|step| {
                    let (alias, object) = step
                        .domain
                        .name
                        .split_once("::")
                        .unwrap_or(("", step.domain.name.as_str()));
                    let object = Identifier::new(object.to_owned()).ok()?;
                    let package = scope.model_spellings().package_identity(unit, alias);
                    model_objects
                        .read(alias, package)
                        .and_then(|objects| objects.get(&object))
                        .cloned()
                        .or_else(|| {
                            self_unit_alias_names
                                .iter()
                                .any(|name| name == &step.domain.name)
                                .then(|| filament_checked::key::DeclarationKey {
                                    package: package_name.clone(),
                                    node: step.domain.name.clone(),
                                })
                        })
                })
                .collect()
        })
        .collect();
    let source_clock_members: BTreeMap<filament_exact::NodeKey, SourceClockMembers> = models
        .iter()
        .flat_map(AdmittedModel::source_clock_members)
        .map(|(key, members)| (key.clone(), members.clone()))
        .collect();
    let evaluator_scope = scope.evaluator_view();
    let evaluator_dispatch_tables = evaluator_dispatch_tables(&dispatch_tables);
    let (checked_task_sets, task_set_facts) = checked_task_sets.publish();
    let (refinements, refinement_facts): (Vec<_>, Vec<_>) = refinements
        .into_iter()
        .map(refinement::RefinementDraft::publish)
        .unzip();
    let (protocols, protocol_facts): (Vec<_>, Vec<_>) = checked_protocols
        .into_iter()
        .map(protocol_clause::ProtocolDraft::publish)
        .unzip();
    let (probabilistic, probabilistic_facts) = probabilistic_model.publish();
    let assurance_profile_selected = self_profile_selections.iter().any(|profile| {
        profile::AssuranceProfile::from_identity(&profile.selection.identity).is_some()
    });
    let mut published_type_invariants = Vec::with_capacity(type_invariants.len());
    let mut type_invariant_facts = BTreeMap::new();
    for draft in type_invariants {
        let (checked, key, facts) = draft.publish();
        published_type_invariants.push(checked);
        type_invariant_facts.insert(key, facts);
    }
    let mut graph = FslCheckedGraph {
        graph_identity: CheckedGraphIdentity::fresh(),
        source,
        profile_selections: self_profile_selections,
        sources: self_sources,
        source_owners: self_source_owners,
        function_sources: self_function_sources,
        package_name,
        scope,
        evaluator_scope,
        evaluation_units,
        functions: std::sync::Arc::new(functions),
        dispatch_tables,
        evaluator_dispatch_tables,
        occurrences,
        occurrences_by_location: OccurrencesByLocation::default(),
        parameter_spans,
        requirements: requirements.into(),
        model_correspondence,
        // A later entry for a key replaces an earlier one, as an insert
        // would: the ranking is stable and collecting keeps the last.
        type_nodes: key_order::sorted_by_key(type_nodes, |(node, _)| node)
            .into_iter()
            .collect(),
        function_check_modes,
        semantic_graph,
        checked_node_keys: std::sync::Arc::new(checked_node_keys),
        use_captures: std::sync::Arc::new(use_captures),
        dependency_references,
        equality_producer_data,
        equality_producer_identities,
        dispatch_producer_decisions,
        effective_limits: limits,
        form_spans,
        type_spans,
        site_spans,
        synthesized_spans,
        clause_declaration_spans,
        embedding,
        model_selections,
        selected_views: self_selected_views,
        selected_exact_identity_rows: self_selected_exact_identity_rows,
        selected_tuple_declaration_rows: self_selected_tuple_declaration_rows,
        operation_effects,
        operation_bodies,
        protocol_population_types,
        model_roots,
        model_root_locations,
        header_layers,
        assurance_profile_selected,
        source_packages,
        source_object_identity_fields,
        extension_selections,
        extension_definitions,
        time_sources: self_time_sources,
        time_units: time_units.clone(),
        state_clause_facts: std::sync::Arc::new(state_clause_facts),
        state_clauses: std::sync::Arc::new(state_clauses),
        operation_clause_facts: std::sync::Arc::new(operation_clause_facts),
        operation_clauses: std::sync::Arc::new(operation_clauses),
        type_invariants: std::sync::Arc::new(published_type_invariants),
        type_invariant_facts: std::sync::Arc::new(type_invariant_facts),
        terminals: std::sync::Arc::new(
            terminals
                .into_iter()
                .map(terminal::TerminalDraft::publish)
                .collect(),
        ),
        timed_models: std::sync::Arc::new(published_timed.0),
        timed_model_facts: std::sync::Arc::new(published_timed.1),
        source_clock_members,
        source_parameter_nodes,
        clock_declaration_table: Default::default(),
        refinements: std::sync::Arc::new(refinements),
        refinement_facts: std::sync::Arc::new(refinement_facts),
        abstractions: self_abstractions,
        guarantee_forms: self_guarantees,
        guarantees: Vec::new(),
        induction_forms: self_inductions,
        inductions: Vec::new(),
        composition_forms: self_compositions,
        compositions: Vec::new(),
        verification_plans: self_verification_plans,
        verification_plan_domain_keys,
        temporal_subject_aliases,
        predicate_names,
        model_names,
        protocol_classes,
        protocols,
        protocol_facts,
        protocol_order: self_protocols
            .iter()
            .map(|protocol| protocol.name.name.clone())
            .collect(),
        protocol_refusals: std::sync::Arc::new(std::mem::take(protocol_check_refusals)),
        unit_refusals: std::sync::Arc::new(unit_refusals),
        unit_refusal_region: None,
        protocol_node_keys: lowered_protocol_members
            .into_iter()
            .map(|(name, members)| {
                (
                    name,
                    filament_checked::construct::checked_protocol_node_keys(
                        Some(members.clause),
                        members.nodes,
                        members.channels,
                        members.roles,
                        members.compensations,
                        members.terminal,
                        members.binders,
                        members.expressions,
                    ),
                )
            })
            .collect(),
        temporal_clauses,
        temporal_clause_facts: std::sync::Arc::new(temporal_clause_facts),
        hyper_nodes,
        hyper_clause_facts: std::sync::Arc::new(hyper_clause_facts),
        finite_hyper_nodes,
        step_relations: std::sync::Arc::new(Vec::new()),
        step_relation_facts: std::sync::Arc::new(Vec::new()),
        step_relation_lowerings: Vec::new(),
        state_graph_claims: std::sync::Arc::new(state_graph_nodes),
        state_graph_claim_facts: std::sync::Arc::new(state_graph_claim_facts),
        synthesis_claims: checked_syntheses
            .iter()
            .zip(&lowered_syntheses)
            .map(|(checked, node)| {
                CheckedSynthesisClaim::new(
                    node.clone(),
                    checked.form.name.name.clone(),
                    checked.form.span,
                )
            })
            .collect(),
        syntheses: checked_syntheses.clone(),
        hybrid_syntheses: checked_hybrid_syntheses,
        hybrid_models: checked_hybrid_models,
        hybrid_claims: checked_hybrid_claim_list,
        hybrid_claim_sites,
        probabilistic: std::sync::Arc::new(probabilistic),
        probabilistic_facts: std::sync::Arc::new(probabilistic_facts),
        task_sets: checked_task_sets,
        task_set_facts,
        operation_frames,
        model_objects,
        model_owners,
        model_non_owners,
        owner_types,
        object_types,
        object_nodes,
        model_populations,
        population_bounds,
        population_keys,
        declaration_keys,
        attempt_spans: regions.attempt_spans,
        abstraction: None,
    };
    graph.check_clock_declaration_table()?;
    // FR-304: the unit's `abstraction` declarations check to the one
    // relation the package carries.
    match graph.check_declared_abstraction() {
        Ok(relation) => graph.abstraction = relation,
        Err(found) => {
            return Err(found
                .into_iter()
                .map(|(index, refusal)| SemanticCheckRefusal {
                    location: graph.abstraction_location(index),
                    cause: Box::new(CheckCause::Abstraction(Box::new(refusal))),
                })
                .collect());
        }
    }
    // FSpec FR-490: the unit's `guarantee` declarations check against the
    // relation and the temporal clauses.
    match graph.derive_guarantees() {
        Ok(()) => {}
        Err(found) => {
            return Err(found
                .into_iter()
                .map(|(index, refusal)| SemanticCheckRefusal {
                    location: graph.guarantee_location(index),
                    cause: Box::new(CheckCause::Abstraction(Box::new(
                        AbstractionRefusal::Guarantee(Box::new(refusal)),
                    ))),
                })
                .collect());
        }
    }
    // FR-1064: the unit's `induction` declarations check against the
    // unit's own functions.
    match graph.check_declared_inductions() {
        Ok(inductions) => graph.inductions = inductions,
        Err(found) => {
            return Err(found
                .into_iter()
                .map(|(index, refusal)| SemanticCheckRefusal {
                    location: graph.induction_location(index),
                    cause: Box::new(CheckCause::Abstraction(Box::new(
                        AbstractionRefusal::Induction(Box::new(refusal)),
                    ))),
                })
                .collect());
        }
    }
    // FSpec FR-491: the unit's `compose` declarations check against the
    // imported component packages.
    match graph.check_declared_compositions() {
        Ok(compositions) => graph.compositions = compositions,
        Err(found) => {
            return Err(found
                .into_iter()
                .map(|(index, refusal)| SemanticCheckRefusal {
                    location: graph.composition_location(index),
                    cause: Box::new(CheckCause::Abstraction(Box::new(
                        AbstractionRefusal::Composition(Box::new(refusal)),
                    ))),
                })
                .collect());
        }
    }
    graph.step_relation_lowerings = lowered_relations;
    let lowered_relations = graph.step_relation_lowerings.clone();
    finish_step_relations(&mut graph, checked_relations, lowered_relations)?;
    // FSpec FR-746 admits no empty checked graph. A type alias is a
    // name for another node and does not itself populate the wire graph,
    // so refuse it here at S3 rather than letting E4 report an empty
    // projection later. Type declarations are kept separately from the
    // expression semantic graph, which is why both inventories are
    // checked.
    if graph.semantic_graph.nodes().next().is_none()
        && graph.type_nodes.is_empty()
        && graph.model_roots.is_empty()
    {
        return Err(vec![SemanticCheckRefusal {
            location: root(Origin::Expression),
            cause: Box::new(CheckCause::EmptyPackage {
                package_name: graph.package_name.clone(),
                sources: graph.sources.clone(),
            }),
        }]);
    }
    // Every occurrence is recorded by now.
    graph.occurrences_by_location = occurrences_by_location(&graph.occurrences);
    reward_validation::check_reward_signs(
        &graph,
        reward_evaluator,
        &mut contract_meter,
        limits.work_budget(),
    )?;
    Ok(graph)
}

/// Lower every checked declaration into the one semantic graph. The lowering
/// borrows the scope, the models and the occurrence map, so they live here
/// until it is finished and then go back into the carried state.
pub(super) fn stage_lowering(cx: &mut Cx<'_>) -> Result<(), Vec<SemanticCheckRefusal>> {
    checkout!(cx; scope,owner,source_owners,models,dispatch_tables,units,protocol_profile,occurrences,contract_meter,package_name,limits,nodes_used,checked_syntheses);
    let drafts_len = cx.drafts.get().len();
    let mut lowering = lowering::Lowering::new_with_source_owners(
        &scope,
        &owner,
        &source_owners,
        &models,
        &dispatch_tables,
        units,
        protocol_profile.as_ref(),
        drafts_len,
        &mut occurrences,
        &mut contract_meter,
        &package_name,
    )
    .with_node_limit(limits.nodes(), nodes_used);
    stage_lower_in_order(cx, &mut lowering, &models)?;
    stage_lower_clauses_and_attempts(cx, &mut lowering, &scope, &models)?;
    stage_lower_remaining(cx, &mut lowering, &scope, &models, &checked_syntheses)?;
    checkout!(cx; lowered_temporal);
    let lowered = stage_finish_lowering(cx, lowering, &lowered_temporal)?;
    checkin!(cx; scope,models,dispatch_tables,occurrences,contract_meter,package_name,limits,checked_syntheses,lowered_temporal);
    stage_assemble_lowered(cx, lowered)
}
