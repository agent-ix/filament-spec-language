// SPDX-License-Identifier: AGPL-3.0-or-later
//! The Admission stage of the checking pass: the refusals that end a check
//! before anything is typed, and what the later stages start from.

use super::super::stage_exec::StageExec;
use super::super::*;
use super::CheckRun;
use crate::check::assemble::{task_set_owner, ClockTypePosition};
use crate::check::timed_model::TimedDrafts;
use filament_checked::key::DeclarationKey;
use filament_checked::model::temporal::TimeSourceKind;
use filament_exact::Rational;
use fsl_foundation::Span;
use ix_trace_rs::implements;

/// A unit's declarations once admitted, with what admission built from them.
pub(in crate::check) struct Admitted {
    /// The declarations, with each admitted `time` source recorded and the
    /// timed reader's rewrite of the state clauses applied.
    pub(in crate::check) declarations: PackageDeclarations,
    /// The checking stage's stage context, already charged by the timed reader.
    pub(in crate::check) exec: StageExec,
    /// The clocks of each timed model.
    pub(in crate::check) timed_drafts: TimedDrafts,
    /// Where each declaration's source lies (FR-096).
    pub(in crate::check) regions: DeclarationRegions,
    /// The task sets and the claims over them.
    pub(in crate::check) checked_task_sets: task_set::TaskSetsDraft,
    /// Whether the unit's header admits its task sets.
    pub(in crate::check) task_sets_admitted: bool,
}

/// Admit `declarations` to typing.
///
/// # Errors
///
/// The first refused verification plan, synthesis domain or timed reader
/// step; else every refused timed declaration; else every refused task set
/// and name; else the first execution point key that names no state clause.
pub(in crate::check) fn admit(
    mut declarations: PackageDeclarations,
    run: &CheckRun<'_>,
) -> Result<Admitted, Vec<SemanticCheckRefusal>> {
    verification_plans(&declarations)?;
    // The checking stage's context, created before the synthesis domains,
    // the time sources and the timed reader so their lookups, keys,
    // unfoldings and every later charge draw on the one budget.
    let mut exec = run.stage_exec();
    let exact = crate::check::exact_ops::Exact::new(exec.bounds(), exec.storage());
    synthesis_domains(&declarations, exact)?;
    let time_sources = admit_timed_declarations(&declarations, &run.limits, exact)?;
    declarations.time_sources.extend(time_sources);
    let timed_drafts = timed_drafts(&mut declarations, &run.limits, &mut exec)?;
    // FR-096: a family limit's locus resolves through the unit's spans.
    let regions = declarations.regions();
    let mut refusals = Vec::new();
    let (checked_task_sets, task_sets_admitted) = task_sets(
        &declarations,
        &run.limits,
        &mut refusals,
        crate::check::exact_ops::Exact::new(exec.bounds(), exec.storage()),
    );
    name_refusals(&declarations, &mut refusals);
    if !refusals.is_empty() {
        return Err(refusals);
    }
    execution_point_keys(&declarations)?;
    Ok(Admitted {
        declarations,
        exec,
        timed_drafts,
        regions,
        checked_task_sets,
        task_sets_admitted,
    })
}

/// The first verification plan that is refused or depends on itself.
fn verification_plans(declarations: &PackageDeclarations) -> Result<(), Vec<SemanticCheckRefusal>> {
    for plan in &declarations.verification_plans {
        if let Some(cause) = verification_plan_refusal(declarations, plan) {
            return Err(vec![SemanticCheckRefusal {
                location: verification_plan_location(&plan.name.name),
                cause: Box::new(cause),
            }]);
        }
        if let Some(edges) = verification_plan_cycle(plan) {
            return Err(vec![SemanticCheckRefusal {
                location: verification_plan_location(&plan.name.name),
                cause: Box::new(CheckCause::DefinitionCycle { edges }),
            }]);
        }
    }
    Ok(())
}

/// The first synthesis whose domain has an unbounded component, refused at
/// its domain name under the synthesis's own site (FR-754-AC-2).
#[implements("FR-754-AC-2")]
fn synthesis_domains(
    declarations: &PackageDeclarations,
    exact: crate::check::exact_ops::Exact<'_>,
) -> Result<(), Vec<SemanticCheckRefusal>> {
    for (index, synthesis) in declarations.synthesis_forms.iter().enumerate() {
        let Some(domain_type) = declarations.synthesis_domain_type(&synthesis.domain.name) else {
            continue;
        };
        let location = lowering::synthesis_location(index, &synthesis.name.name);
        if let Some(component) = synthesis::first_unbounded_component(
            &declarations.types,
            domain_type.value_type(),
            exact,
        )
        .map_err(|stop| vec![crate::check::stage_exec::stop_refusal(&location, &stop)])?
        {
            return Err(vec![SemanticCheckRefusal {
                location,
                cause: Box::new(CheckCause::SynthesisUnboundedDomain {
                    component,
                    span: synthesis.domain.span,
                }),
            }]);
        }
    }
    Ok(())
}

/// The timed facet gate (FR-230): refuses incomplete timed declarations and
/// returns each admitted `time` source.
#[implements("FR-230-AC-7")]
fn admit_timed_declarations(
    declarations: &PackageDeclarations,
    limits: &CheckingLimits,
    exact: crate::check::exact_ops::Exact<'_>,
) -> Result<Vec<ModelTimeSource>, Vec<SemanticCheckRefusal>> {
    // FR-230: S2 retains every timed declaration independent of header
    // selection. S3 owns the facet gate and keeps incomplete timed
    // constructs from silently entering the checked package.
    if declarations.timed_forms.is_empty() {
        return Ok(Vec::new());
    }
    let required = crate::value::layer::HeaderLayer::TemporalComplete;
    let selected = declarations.header_layers.clone();
    let admitted = crate::value::layer::HeaderLayer::closure(&selected).contains(&required);
    let units = time_units::TimeUnits::new(
        &declarations.units,
        &declarations.nominal_spans,
        &declarations.models,
        &declarations.dimension_equivalences,
        &declarations.source,
        &declarations.package_name,
        exact,
    )
    .map_err(|stop| vec![units_stopped(&stop)])?
    .owned_by(&declarations.source_owners, &declarations.package_name);
    // The model a `time invariant` or `urgent` declaration belongs
    // to (FR-230 "Timed facet gate"): the one model the unit's
    // `time` members name, else the unit's one selected model.
    let timed_model: Option<&str> = {
        let named: std::collections::BTreeSet<&str> = declarations
            .timed_forms
            .iter()
            .filter_map(|form| match form {
                TimedDeclaration::TimeSource { form, .. } => Some(form.model.name.as_str()),
                TimedDeclaration::TimeInvariant(_)
                | TimedDeclaration::Urgent(_)
                | TimedDeclaration::ClockType(_) => None,
            })
            .collect();
        match (named.len(), declarations.models.as_slice()) {
            (1, _) => named.into_iter().next(),
            (0, [model]) => model.alias(),
            _ => None,
        }
    };

    let mut time_sources = Vec::new();
    let mut seen_time_sources = BTreeMap::new();
    let refusals = declarations
        .timed_forms
        .iter()
        .filter_map(|form| {
            if admitted {
                if let TimedDeclaration::TimeSource {
                    form: source,
                    owner,
                } = form
                {
                    return match admit_time_source(
                        declarations,
                        &units,
                        source,
                        owner,
                        &mut seen_time_sources,
                        limits,
                        exact,
                    ) {
                        Ok(time_source) => {
                            time_sources.push(time_source);
                            None
                        }
                        Err(refusal) => Some(refusal),
                    };
                }
                // FR-230 "Clock-typed positions": a `Clock` in a
                // declared type position is admitted (the assembler
                // kept its declaration out of the value world); one
                // inside an expression has no checked form.
                if let TimedDeclaration::ClockType(position) = form {
                    return clock_position_refusal(position);
                }
                // A time invariant and an `urgent` declaration are
                // checked with the clauses they read (`timed_model`).
                return None;
            }
            let cause = CheckCause::Temporal(Edge::new(TemporalCause::TimedFacetRequired {
                construct: form.construct(),
                owner: form.owner(timed_model).to_owned(),
                selected: selected.clone(),
                required,
                span: form.span(),
            }));
            Some(owned(form.source_owner(), cause))
        })
        .collect::<Vec<_>>();
    if !refusals.is_empty() {
        return Err(refusals);
    }
    Ok(time_sources)
}

/// One `time` member of an admitted unit, resolved against its model.
#[implements("FR-230-AC-38", "FR-230-AC-73", "FR-230-AC-74", "FR-230-AC-76")]
fn admit_time_source<'a>(
    declarations: &'a PackageDeclarations,
    units: &time_units::TimeUnits,
    source: &'a fsl_forms::TimeSourceForm,
    owner: &str,
    seen_time_sources: &mut BTreeMap<(Option<&'a String>, &'a str), Span>,
    limits: &CheckingLimits,
    exact: crate::check::exact_ops::Exact<'_>,
) -> Result<ModelTimeSource, SemanticCheckRefusal> {
    // FR-480 "Selections and imports": the model the
    // time source's own unit binds its alias to.
    let alias = source.model.name.as_str();
    let unit = declarations.source_owners.get(owner);
    let stopped = |stop: filament_exact::Stop| {
        crate::check::stage_exec::stop_refusal(&owned_location(owner), &stop)
    };
    let mut timed = declarations
        .model_spellings
        .model(&declarations.models, unit, alias);
    if timed.is_none() && source.owner.is_none() {
        for model in declarations
            .models
            .iter()
            .filter(|model| model.visible_in(unit))
        {
            if model
                .source_object_time_node(alias, exact)
                .map_err(stopped)?
                .is_some()
            {
                timed = Some(model);
                break;
            }
        }
    }
    // FR-230: at most one `time` member per state model, so
    // two aliases of one package are one key; an alias
    // that did not resolve keys by its spelling.
    let identity = timed.map(|model| &model.selection().identity);
    let key = (identity, if identity.is_some() { "" } else { alias });
    if let Some(&first) = seen_time_sources.get(&key) {
        return Err(SemanticCheckRefusal {
            location: owned_location(owner),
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
    let refuse = |cause| owned(owner, CheckCause::Temporal(Edge::new(cause)));
    let missing = |segment: &fsl_forms::DeclaredName| {
        refuse(TemporalCause::MissingTimedModel {
            name: segment.name.clone(),
            span: segment.span,
        })
    };
    let model = timed.ok_or_else(|| missing(&source.model))?;
    let model_node = if let Some(member) = &source.owner {
        let qualified = format!("{alias}::{}", member.name);
        let crate::check::model_spelling::Spelled::Model(Some(binding)) =
            declarations.model_spellings.spelled(unit, &qualified)
        else {
            return Err(missing(member));
        };
        model
            .qualified_time_node(member, binding.object.as_ref(), exact)
            .map_err(stopped)?
            .map_err(refuse)?
    } else if let Some(node) = model
        .source_object_time_node(alias, exact)
        .map_err(stopped)?
    {
        node
    } else {
        match model
            .object_type_model_node_keys(exact)
            .map_err(stopped)?
            .as_slice()
        {
            [] => return Err(missing(&source.model)),
            [node] => node.clone(),
            _ => {
                return Err(refuse(TemporalCause::AmbiguousTimedModel {
                    name: source.model.name.clone(),
                    span: source.model.span,
                }))
            }
        }
    };
    let target = match units.target(&source.unit.name, exact) {
        Ok(Some(target)) => target,
        Err(TimeUnitCause::Stopped(stop)) => return Err(stopped(stop)),
        Ok(None) => {
            return Err(SemanticCheckRefusal {
                location: owned_location(owner),
                cause: Box::new(CheckCause::Temporal(Edge::new(
                    TemporalCause::MalformedTimeUnit {
                        name: source.unit.name.clone(),
                        span: source.unit.span,
                    },
                ))),
            });
        }
        Err(cause) => {
            return Err(SemanticCheckRefusal {
                location: owned_location(owner),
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
            let (resolved, period) = tick_period(
                Owner {
                    declarations,
                    key: owner,
                },
                units,
                model,
                operation,
                period,
                &target,
                limits,
                exact,
            )?;
            let declaring_node = match model
                .operation_anchor_declaration(resolved)
                .and_then(|(id, _)| model.type_key(id))
            {
                Some(key) if source.owner.is_some() => {
                    model.model_node_key(key, exact).map_err(stopped)?
                }
                _ => None,
            };
            if source.owner.is_some() && declaring_node.as_ref() != Some(&model_node) {
                return Err(refuse(TemporalCause::MissingTickOperation {
                    name: operation.name.clone(),
                    span: operation.span,
                }));
            }
            tick_operation_key = Some(resolved.clone());
            tick_operation_span = Some(operation.span);
            TimeSourceKind::Tick {
                operation: resolved.node.clone(),
                period,
            }
        }
    };
    Ok(ModelTimeSource {
        model: source.model.name.clone(),
        span: source.span,
        declared_in: declarations.source_owners.get(owner).cloned(),
        model_node,
        tick_operation_key,
        tick_operation_span,
        tick_operation_anchor: None,
        source: source_kind,
        unit: source.unit.name.clone(),
        unit_node: target.unit(),
        time_dimension: target.dimension(),
        nominal_nodes: target.nominal_nodes().to_vec(),
    })
}

/// The counted operation of a `tick` source and its period in `target`'s unit.
#[allow(clippy::too_many_arguments)]
fn tick_period<'a>(
    owner: Owner<'_>,
    units: &time_units::TimeUnits,
    model: &'a AdmittedModel,
    operation: &fsl_forms::NameForm,
    period: &fsl_forms::QuantityForm,
    target: &time_units::TimeScale,
    limits: &CheckingLimits,
    exact: crate::check::exact_ops::Exact<'_>,
) -> Result<(&'a DeclarationKey, Rational), SemanticCheckRefusal> {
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
        return Err(SemanticCheckRefusal {
            location: owner.location(),
            cause: Box::new(CheckCause::Temporal(Edge::new(cause))),
        });
    };
    let magnitude =
        match probabilistic::exact_value(&period.magnitude, limits.rational_bits(), exact) {
            Ok(value) => value,
            Err(probabilistic::ExactFault::Stopped(stop)) => {
                return Err(crate::check::stage_exec::stop_refusal(
                    &owner.location(),
                    &stop,
                ));
            }
            Err(probabilistic::ExactFault::ZeroDenominator) => {
                return Err(SemanticCheckRefusal {
                    location: owner.location(),
                    cause: Box::new(CheckCause::Temporal(Edge::new(
                        TemporalCause::ZeroDenominator {
                            span: period.magnitude.span,
                        },
                    ))),
                });
            }
            Err(probabilistic::ExactFault::AboveCeiling { bits }) => {
                return Err(SemanticCheckRefusal {
                    location: owner.location(),
                    cause: Box::new(CheckCause::ResourceExhausted(Box::new(StageLimitCause {
                        stage: CheckingStage::Typing,
                        kind: CheckingLimitKind::RationalBits,
                        limit: limits.rational_bits(),
                        actual: u128::from(bits),
                        region: owner.region(period.magnitude.span),
                    }))),
                });
            }
        };
    let converted = match units.convert(&magnitude, &period.unit.name, target, exact) {
        Ok(value) => value,
        Err(TimeUnitCause::Stopped(stop)) => {
            return Err(crate::check::stage_exec::stop_refusal(
                &owner.location(),
                &stop,
            ));
        }
        Err(cause) => {
            // A period of another time
            // dimension refuses at the
            // period; one that is no time
            // unit, at the unit.
            let span = if matches!(cause, TimeUnitCause::OtherTimeDimension { .. }) {
                period.span
            } else {
                period.unit.span
            };
            return Err(SemanticCheckRefusal {
                location: owner.location(),
                cause: Box::new(CheckCause::Temporal(Edge::new(
                    TemporalCause::TimeQuantity {
                        cause: Box::new(cause),
                        span,
                    },
                ))),
            });
        }
    };
    if converted.is_zero() || converted.numerator().is_negative() {
        return Err(SemanticCheckRefusal {
            location: owner.location(),
            cause: Box::new(CheckCause::Temporal(Edge::new(
                TemporalCause::InvalidTickPeriod { span: period.span },
            ))),
        });
    }
    Ok((*resolved, converted))
}

/// The refusal of a `Clock` position that has no checked form.
fn clock_position_refusal(position: &ClockTypePosition) -> Option<SemanticCheckRefusal> {
    match position.site {
        ClockSite::Declaration => None,
        // FR-230 "Records, tuples and unions": a
        // clock-bearing value read whole, or a
        // literal with a clock component outside a
        // reset.
        ClockSite::Expression(used) => Some(SemanticCheckRefusal {
            location: owned_location(&position.owner),
            cause: Box::new(CheckCause::Temporal(Edge::new(match used {
                ClockUse::Literal => TemporalCause::ClockWrite {
                    span: position.span,
                },
                ClockUse::Conversion | ClockUse::Instances | ClockUse::Accumulation => {
                    TemporalCause::ClockReadOutsideConstraint {
                        span: position.span,
                    }
                }
            }))),
        }),
    }
}

/// The timed reader's drafts, read before the state clauses are typed.
fn timed_drafts(
    declarations: &mut PackageDeclarations,
    limits: &CheckingLimits,
    exec: &mut StageExec,
) -> Result<TimedDrafts, Vec<SemanticCheckRefusal>> {
    // FR-230: the clocks of each timed model, read out of the state
    // clauses before they are typed.
    let units = time_units::TimeUnits::new(
        &declarations.units,
        &declarations.nominal_spans,
        &declarations.models,
        &declarations.dimension_equivalences,
        &declarations.source,
        &declarations.package_name,
        crate::check::exact_ops::Exact::new(exec.bounds(), exec.storage()),
    )
    .map_err(|stop| vec![units_stopped(&stop)])?
    .owned_by(&declarations.source_owners, &declarations.package_name);
    timed_model::prepare(
        &timed_model::Inputs {
            models: &declarations.models,
            types: &declarations.types,
            time_sources: &declarations.time_sources,
            timed_forms: &declarations.timed_forms,
            source_owners: &declarations.source_owners,
            spellings: &declarations.model_spellings,
            clock_reading: &declarations.clock_reading,
            operation_bodies: &declarations.operation_bodies,
            units: &units,
            rational_bits: limits.rational_bits(),
            nodes: limits.nodes(),
            model_spans: &declarations.declared_type_spans,
            locate: &|span| {
                region::region(
                    &declarations.source,
                    declarations.embedding.as_deref(),
                    span,
                )
            },
            exact: crate::check::exact_ops::Exact::new(exec.bounds(), exec.storage()),
        },
        &mut declarations.state_clauses,
    )
    .map_err(|refusal| vec![refusal])
}

/// The task sets and the claims over them; `true` when the unit's header
/// admits them. Every defect is appended to `refusals`.
fn task_sets(
    declarations: &PackageDeclarations,
    limits: &CheckingLimits,
    refusals: &mut Vec<SemanticCheckRefusal>,
    exact: crate::check::exact_ops::Exact<'_>,
) -> (task_set::TaskSetsDraft, bool) {
    // FSL FR-246: the task sets and the claims over them. They are timed
    // forms, so FR-230's facet gate admits them; every defect is reported.
    let mut checked_task_sets = task_set::TaskSetsDraft::default();
    let mut task_sets_admitted = false;
    if !declarations.task_set_forms.is_empty() {
        let required = crate::value::layer::HeaderLayer::TemporalComplete;
        let selected = declarations.header_layers.clone();
        let admitted = crate::value::layer::HeaderLayer::closure(&selected).contains(&required);
        task_sets_admitted = admitted;
        if admitted {
            let checked = time_units::TimeUnits::new(
                &declarations.units,
                &declarations.nominal_spans,
                &declarations.models,
                &declarations.dimension_equivalences,
                &declarations.source,
                &declarations.package_name,
                exact,
            )
            .and_then(|units| {
                task_set::check(
                    &declarations.task_set_forms,
                    &units,
                    limits.rational_bits(),
                    &declarations.package_name,
                    exact,
                )
            });
            let checked = match checked {
                Ok(checked) => checked,
                Err(stop) => {
                    refusals.push(units_stopped(&stop));
                    return (checked_task_sets, task_sets_admitted);
                }
            };
            for (index, finding) in checked.findings {
                let owner = task_set_owner(index);
                refusals.push(SemanticCheckRefusal {
                    location: owned_location(&owner),
                    cause: Box::new(match finding {
                        task_set::Finding::Cause(cause) => CheckCause::Temporal(Edge::new(cause)),
                        task_set::Finding::RationalBits { span, bits } => {
                            CheckCause::ResourceExhausted(Box::new(StageLimitCause {
                                stage: CheckingStage::Typing,
                                kind: CheckingLimitKind::RationalBits,
                                limit: limits.rational_bits(),
                                actual: u128::from(bits),
                                region: Owner {
                                    declarations,
                                    key: &owner,
                                }
                                .region(span),
                            }))
                        }
                    }),
                });
            }
            checked_task_sets = checked.model;
        } else {
            refusals.extend(
                declarations
                    .task_set_forms
                    .iter()
                    .enumerate()
                    .map(|(index, form)| SemanticCheckRefusal {
                        location: owned_location(&task_set_owner(index)),
                        cause: Box::new(CheckCause::Temporal(Edge::new(
                            TemporalCause::TimedFacetRequired {
                                construct: form.construct(),
                                owner: form.owner(),
                                selected: selected.clone(),
                                required,
                                span: form.span(),
                            },
                        ))),
                    }),
            );
        }
    }
    (checked_task_sets, task_sets_admitted)
}

/// Every declaration name used twice, then every function parameter written
/// in the reserved slot form.
fn name_refusals(declarations: &PackageDeclarations, refusals: &mut Vec<SemanticCheckRefusal>) {
    // One pass groups every declaration by name, so the
    // duplicate check is a map lookup per declaration, not a pairwise
    // comparison. Each group's declarations stay in declaration order,
    // functions first. FR-104/FR-109: state clauses and functions share
    // one selection namespace, so a clause named like another clause or
    // a function refuses at every declaration of the name.
    let mut by_name: BTreeMap<&str, Vec<Location>> = BTreeMap::new();
    for (index, function) in declarations.functions.iter().enumerate() {
        by_name
            .entry(function.name.as_str())
            .or_default()
            .push(body_location(index, &function.name));
    }
    for (index, clause) in declarations.state_clauses.iter().enumerate() {
        by_name
            .entry(clause.name.as_str())
            .or_default()
            .push(clause_location(index, &clause.name));
    }
    let declared = declarations
        .functions
        .iter()
        .enumerate()
        .map(|(index, function)| (function.name.as_str(), body_location(index, &function.name)))
        .chain(
            declarations
                .state_clauses
                .iter()
                .enumerate()
                .map(|(index, clause)| {
                    (clause.name.as_str(), clause_location(index, &clause.name))
                }),
        );
    for (name, location) in declared {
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
    for (index, function) in declarations.functions.iter().enumerate() {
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
}

/// Every execution point key names a state clause.
fn execution_point_keys(
    declarations: &PackageDeclarations,
) -> Result<(), Vec<SemanticCheckRefusal>> {
    if let Some(name) = declarations.execution_point_keys.iter().find(|name| {
        !declarations
            .state_clauses
            .iter()
            .any(|clause| &clause.name == *name)
    }) {
        return Err(vec![SemanticCheckRefusal {
            location: root(Origin::Expression),
            cause: Box::new(CheckCause::MissingName(name.clone())),
        }]);
    }
    Ok(())
}

/// A declaration by its key among the package's source owners: its declared
/// name, or its `time_source_owner` or [`task_set_owner`] key. A refusal
/// of it is located in the unit that declares it, not the package's
/// primary unit (QSL-4663).
#[derive(Clone, Copy)]
struct Owner<'d> {
    declarations: &'d PackageDeclarations,
    key: &'d str,
}

impl Owner<'_> {
    fn location(self) -> Location {
        owned_location(self.key)
    }

    /// `span` as a region of the declaring unit, through the native
    /// embedding only when that unit is the primary one.
    #[implements("FR-096-AC-1")]
    fn region(self, span: Span) -> Option<SourceRegion> {
        let declarations = self.declarations;
        let source = declarations
            .source_owners
            .get(self.key)
            .unwrap_or(&declarations.source);
        let embedding = (source == &declarations.source)
            .then_some(declarations.embedding.as_deref())
            .flatten();
        region::region(source, embedding, span)
    }
}

/// The root of the declaration whose source-owner key is `key`, which
/// `DeclarationRegions::refusal_region` resolves in the unit that declares
/// it.
/// The refusal of a stop that ended reading the unit graph's time units,
/// which belong to no one declaration.
fn units_stopped(stop: &filament_exact::Stop) -> SemanticCheckRefusal {
    crate::check::stage_exec::stop_refusal(&root(Origin::Expression), stop)
}

fn owned_location(key: &str) -> Location {
    root(Origin::TypeDeclaration {
        name: key.to_owned(),
    })
}

/// A refusal with `cause` of the declaration whose source-owner key is
/// `key`.
fn owned(key: &str, cause: CheckCause) -> SemanticCheckRefusal {
    SemanticCheckRefusal {
        location: owned_location(key),
        cause: Box::new(cause),
    }
}
