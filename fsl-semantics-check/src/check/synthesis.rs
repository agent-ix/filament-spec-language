// SPDX-License-Identifier: AGPL-3.0-or-later
//! S3 finite-domain analysis for FR-754 synthesis declarations.

use filament_checked::node::NodeKind;
use filament_exact::{IllTypedCause, ValueType};
use filament_semantic_value::declaration::TypeEnvironment;
use filament_semantic_value::location::ExpressionLocation as Location;
use filament_semantic_value::quantity::UnitTable;
use ix_trace_rs::implements;

use super::check::NamedScope;
use super::source_facts::PlanFacts;
use super::{CheckCause, Scope, SemanticCheckRefusal, Signatures, Typer};
use crate::family::{CheckContext, DiagnosticSink, FamilyContractStageLimits, ScopeStack};
use filament_checked::model::plan::CheckedPlan;
use filament_checked::CheckedBody;

/// The checked source identity needed to name an emitted synthesis claim.
///
/// The package writer uses the authored name and complete declaration span
/// rather than reconstructing either from the graph node.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedSynthesisClaim {
    node: filament_exact::NodeKey,
    name: String,
    span: fsl_foundation::Span,
}

impl CheckedSynthesisClaim {
    pub(crate) fn new(
        node: filament_exact::NodeKey,
        name: String,
        span: fsl_foundation::Span,
    ) -> Self {
        Self { node, name, span }
    }

    /// The structural node emitted for this declaration.
    pub fn node(&self) -> &filament_exact::NodeKey {
        &self.node
    }

    /// The authored synthesis declaration name.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// The complete authored declaration span.
    pub fn span(&self) -> fsl_foundation::Span {
        self.span
    }
}

/// One synthesis declaration after its names and expressions pass S3.
#[derive(Debug)]
pub struct CheckedSynthesis {
    /// The declaration's position in the source synthesis list.
    pub(crate) source_index: usize,
    /// The S2 declaration and its authored spans.
    pub(crate) form: fsl_forms::SynthesisForm,
    /// The full identity of the profile selected by the declaration's
    /// authored `using` alias.
    pub(crate) profile_identity: Option<String>,
    /// The resolved candidate grammar type.
    pub(crate) grammar: ValueType,
    /// The resolved finite candidate domain type.
    pub(crate) domain: ValueType,
    /// The checked `satisfies` block.
    pub(crate) satisfies: CheckedBody,
    /// The checked objective when the declaration has one.
    pub(crate) objective: Option<CheckedBody>,
    /// Names of the satisfies expression's slots, including its local binders.
    pub(crate) slot_names: Vec<String>,
    /// Names of the independently typed objective's slots and local binders.
    pub(crate) objective_slot_names: Vec<String>,
    /// The compound units the `satisfies` and objective expressions formed,
    /// kept until lowering keys each one's type node.
    pub(crate) formed_units: UnitTable,
    /// The plan value of a plan synthesis (FSpec FR-800), whose grammar is a
    /// model object type.
    pub(crate) plan: Option<CheckedPlan>,
    /// The FSL-only facts of `plan`, for the synthesis declaration at
    /// `source_index`.
    pub(crate) plan_facts: Option<PlanFacts>,
}

impl CheckedSynthesis {
    /// The source-order position used by S4 locations for this declaration.
    pub fn source_index(&self) -> usize {
        self.source_index
    }

    /// The authored declaration name used by checked-package claim selection.
    pub fn name(&self) -> &str {
        &self.form.name.name
    }

    /// The exact profile identity selected by this synthesis declaration.
    #[implements("FSpec-FR-806-AC-9")]
    pub fn profile_identity(&self) -> Option<&str> {
        self.profile_identity.as_deref()
    }

    /// The complete source span of this declaration.
    pub fn span(&self) -> fsl_foundation::Span {
        self.form.span
    }

    /// The plan value's declarations when this is a plan synthesis (FSpec
    /// FR-800), whose checked expressions read the plan through them.
    pub fn plan(&self) -> Option<&CheckedPlan> {
        self.plan.as_ref()
    }

    /// The FSL-only facts of [`Self::plan`]: its scope, operation enum,
    /// time source, probability node and random parameters.
    pub fn plan_facts(&self) -> Option<&PlanFacts> {
        self.plan_facts.as_ref()
    }

    /// Whether the plan grammar is a hybrid declaration (FSpec FR-819).
    #[implements("FR-1021-AC-3")]
    pub fn is_hybrid_plan(&self) -> bool {
        self.plan_facts.as_ref().is_some_and(PlanFacts::hybrid)
    }

    /// The terminal mode named by a hybrid plan's checked goal, when the
    /// goal contains a qualified `Model::Mode::Case` member.
    #[implements("FR-1021-AC-3")]
    pub fn hybrid_goal_mode(&self) -> Option<&str> {
        if !self.is_hybrid_plan() {
            return None;
        }
        let expression = &self.form.satisfies.expression;
        let fsl_forms::ExprNode::Binary {
            operator: fsl_forms::BinaryOperator::Equal,
            left,
            right,
        } = expression.root().node()
        else {
            return None;
        };
        let fsl_forms::ExprNode::Field { operand, field, .. } = expression.at(*left).node() else {
            return None;
        };
        if field != "mode" {
            return None;
        }
        let fsl_forms::ExprNode::Field { field, .. } = expression.at(*operand).node() else {
            return None;
        };
        if field != "final" {
            return None;
        }
        let fsl_forms::ExprNode::Name(name) = expression.at(*right).node() else {
            return None;
        };
        (name.segments.len() >= 3
            && name
                .segments
                .get(name.segments.len() - 2)
                .is_some_and(|part| part == "Mode"))
        .then(|| name.segments.last().map(String::as_str))
        .flatten()
    }

    /// The checked finite domain type.
    pub fn domain(&self) -> &ValueType {
        &self.domain
    }

    /// The authored model alias selecting a plan grammar.
    pub fn grammar_model(&self) -> Option<&str> {
        self.form
            .grammar
            .name
            .rsplit_once("::")
            .map(|(alias, _)| alias)
    }

    /// The authored grammar name of this synthesis.
    pub fn grammar_name(&self) -> &str {
        &self.form.grammar.name
    }

    /// The checked grammar type.
    pub fn grammar(&self) -> &ValueType {
        &self.grammar
    }

    /// The checked satisfaction expression.
    pub fn satisfies(&self) -> &CheckedBody {
        &self.satisfies
    }

    /// The checked objective expression, when authored.
    pub fn objective(&self) -> Option<&CheckedBody> {
        self.objective.as_ref()
    }

    /// Whether the objective is exactly the candidate binder, whose value
    /// order proves the first satisfying value optimal.
    pub fn objective_is_candidate(&self) -> bool {
        self.objective
            .as_ref()
            .is_some_and(|body| matches!(body.root().kind(), NodeKind::Local(_)))
    }

    /// The satisfies expression's binder names in evaluation frame order.
    pub fn slot_names(&self) -> &[String] {
        &self.slot_names
    }

    /// The objective's normalized text: its tokens joined by one space,
    /// comments dropped, as the emitted node's `text` binding carries it.
    pub fn objective_source(&self) -> Option<&str> {
        Some(self.form.objective.as_ref()?.text.as_str())
    }

    /// Objective direction, when the declaration has an objective.
    pub fn objective_direction(&self) -> Option<&'static str> {
        Some(match self.form.objective.as_ref()?.direction {
            fsl_forms::SynthesisDirectionForm::Minimize => "minimize",
            fsl_forms::SynthesisDirectionForm::Maximize => "maximize",
        })
    }
}

/// Resolve and type-check each source synthesis declaration (FR-754 S3).
pub(crate) struct SynthesisCheckContext<'a> {
    pub(crate) scope: &'a Scope,
    pub(crate) signatures: &'a Signatures,
    pub(crate) source: &'a fsl_foundation::source::provenance::RawSourceRef,
    pub(crate) source_owners:
        &'a std::collections::BTreeMap<String, fsl_foundation::source::provenance::RawSourceRef>,
    pub(crate) package_name: &'a str,
    /// The profile identities selected by this unit's authored aliases.
    pub(crate) profile_selections: &'a [fsl_foundation::selection::AuthoredProfileSelection],
    pub(crate) models: &'a [super::lowering::AdmittedModel],
    /// Names of hybrid declarations; their plan syntheses use the separate
    /// FSpec FR-819 checked representation.
    pub(crate) hybrid_models: &'a std::collections::BTreeSet<String>,
    pub(crate) probabilistic: &'a [super::ProbabilisticDeclaration],
    pub(crate) time_sources: &'a [super::temporal_clause::ModelTimeSource],
    pub(crate) hybrids: &'a [super::HybridDeclaration],
    pub(crate) dispatch_tables: &'a [filament_checked::model::dispatch::DispatchTable],
    pub(crate) sealing_exec: &'a mut super::stage_exec::StageExec,
    /// The check's own `s3.*` limits, which each synthesis body is typed
    /// under (FR-255 "Behavior" 13).
    pub(crate) limits: super::CheckingLimits,
}

/// The checked syntheses and the `s3.nodes` units their claim bodies used,
/// which the package's running total starts from (NFR-011: the bound is per
/// checked package).
pub(crate) type CheckedForms = (Vec<CheckedSynthesis>, u64);

#[implements("FR-255-AC-54")]
#[implements(
    "FSpec-FR-806-AC-9",
    "FSpec-FR-808-AC-1",
    "FSpec-FR-808-AC-2",
    "FSpec-FR-808-AC-3"
)]
#[implements("FR-1021-AC-3")]
#[implements("FR-400-AC-74")]
pub(crate) fn check_forms(
    forms: &[fsl_forms::SynthesisForm],
    context: SynthesisCheckContext<'_>,
) -> Result<CheckedForms, Vec<SemanticCheckRefusal>> {
    let SynthesisCheckContext {
        scope,
        signatures,
        source,
        source_owners,
        package_name,
        profile_selections,
        models,
        hybrid_models,
        probabilistic,
        time_sources,
        hybrids,
        dispatch_tables,
        sealing_exec,
        limits,
    } = context;
    let mut checked = Vec::with_capacity(forms.len());
    let mut nodes_used = 0_u64;
    for (index, form) in forms.iter().enumerate() {
        if hybrid_models.contains(&form.grammar.name) {
            continue;
        }
        let location = super::lowering::synthesis_location(index, &form.name.name);
        let satisfies_location =
            super::lowering::synthesis_satisfies_location(index, &form.name.name);
        let objective_location =
            super::lowering::synthesis_objective_location(index, &form.name.name);
        // A synthesis reads the populations of the packages its own unit binds
        // its aliases to, as every other form of that unit does (FR-480-AC-21).
        let named = NamedScope::of(models, scope, source_owners.get(&form.name.name));
        let random_parameters =
            random_parameter_positions(scope, source_owners.get(&form.name.name), probabilistic);
        let Some(domain) = named_type(
            scope,
            source_owners.get(&form.name.name),
            &form.domain.name,
            super::exact_ops::Exact::new(sealing_exec.bounds(), sealing_exec.storage()),
        )
        .map_err(|stop| vec![super::stage_exec::stop_refusal(&location, &stop)])?
        else {
            return Err(vec![SemanticCheckRefusal {
                location,
                cause: Box::new(CheckCause::MissingQualifiedName(form.domain.clone())),
            }]);
        };
        let hybrid = hybrids.iter().find(|hybrid| {
            hybrid.form.name.name == form.grammar.name
                || hybrid.form.name.name
                    == form
                        .grammar
                        .name
                        .rsplit("::")
                        .next()
                        .unwrap_or(&form.grammar.name)
        });
        let grammar = if hybrid.is_some() {
            ValueType::String
        } else {
            let Some(grammar) = named_type(
                scope,
                source_owners.get(&form.name.name),
                &form.grammar.name,
                super::exact_ops::Exact::new(sealing_exec.bounds(), sealing_exec.storage()),
            )
            .map_err(|stop| vec![super::stage_exec::stop_refusal(&location, &stop)])?
            else {
                return Err(vec![SemanticCheckRefusal {
                    location,
                    cause: Box::new(CheckCause::MissingQualifiedName(form.grammar.clone())),
                }]);
            };
            grammar
        };
        let model_name = form.grammar.name.rsplit_once("::").map(|(model, _)| model);
        let time_source = model_name.and_then(|model| {
            time_sources
                .iter()
                .enumerate()
                .find(|(_, source)| source.model == model)
        });

        // FSpec FR-800: a grammar that is a model object type selects plan
        // synthesis, whose candidate is the plan and whose domain is the
        // plan lengths, never negative.
        let mut plan = if let Some(hybrid) = hybrid {
            Some(
                super::plan_value::declare_hybrid(
                    scope,
                    form,
                    &hybrid.form,
                    source_owners.get(&form.name.name).unwrap_or(source),
                    package_name,
                    &location,
                    super::exact_ops::Exact::new(sealing_exec.bounds(), sealing_exec.storage()),
                )
                .map_err(|refusal| vec![refusal])?,
            )
        } else {
            match &grammar {
                ValueType::Reference(object) => {
                    if let Some(component) = first_unbounded_component(
                        scope.types(),
                        &domain,
                        super::exact_ops::Exact::new(sealing_exec.bounds(), sealing_exec.storage()),
                    )
                    .map_err(|stop| vec![super::stage_exec::stop_refusal(&location, &stop)])?
                    {
                        return Err(vec![SemanticCheckRefusal {
                            location: location.clone(),
                            cause: Box::new(CheckCause::SynthesisUnboundedDomain {
                                component,
                                span: form.domain.span,
                            }),
                        }]);
                    }
                    let lengths = matches!(&domain, ValueType::Int(lengths) if !lengths.lower().is_negative());
                    if !lengths {
                        return Err(vec![SemanticCheckRefusal::ill_typed(
                            &location,
                            IllTypedCause::TypeMismatch,
                        )]);
                    }
                    Some(
                        super::plan_value::declare(
                            scope,
                            super::plan_value::PlanValueContext {
                                named: &named,
                                form,
                                grammar: object,
                                random_parameters: &random_parameters,
                                time_source,
                                source: source_owners.get(&form.name.name).unwrap_or(source),
                                package_name,
                                location: &location,
                                exact: super::exact_ops::Exact::new(
                                    sealing_exec.bounds(),
                                    sealing_exec.storage(),
                                ),
                            },
                        )
                        .map_err(|refusal| vec![refusal])?,
                    )
                }
                _ => None,
            }
        };
        if let Some((plan, facts)) = &mut plan {
            if let Some(handle) = plan.shape().receiver_union().cloned() {
                // Use the same source ownership, model correspondence and
                // lowering path as final emission. FR441 binds the member to
                // this settled structural id, never the private plan handle.
                // Reuse the owning checker session context and cancellation.
                let owner = super::node_key::SourceOwner::from(source);
                let owners = source_owners
                    .iter()
                    .map(|(name, source)| {
                        (name.clone(), super::node_key::SourceOwner::from(source))
                    })
                    .collect();
                let units = facts
                    .scope
                    .types()
                    .units()
                    .checked_copy(sealing_exec.bounds(), sealing_exec.storage())
                    .map_err(|stop| vec![super::stage_exec::stop_refusal(&location, &stop)])?;
                let mut occurrences = super::family::DeclarationOccurrences::default();
                let mut sealing = super::lowering::Lowering::new_with_source_owners(
                    &facts.scope,
                    &owner,
                    &owners,
                    models,
                    dispatch_tables,
                    units,
                    None,
                    0,
                    &mut occurrences,
                    sealing_exec,
                    package_name,
                );
                let settled = sealing
                    .type_node(&ValueType::Composite(handle.clone()), &location)
                    .map_err(|refusal| vec![refusal])?;
                drop(sealing);
                facts
                    .scope
                    .seal_plan_union(
                        handle,
                        settled,
                        sealing_exec.bounds(),
                        sealing_exec.storage(),
                    )
                    .map_err(|stop| vec![super::stage_exec::stop_refusal(&location, &stop)])?
                    .ok_or_else(|| {
                        vec![SemanticCheckRefusal {
                            location: location.clone(),
                            cause: Box::new(CheckCause::InternalFault(Box::new(
                                super::refusal::KeyFault::StageFault(
                                    filament_semantic_value::catalog::InternalFault::new(
                                        "S3",
                                        "plan-receiver-union-seal",
                                    ),
                                ),
                            ))),
                        }]
                    })?;
            }
        }
        let converts = plan.is_some()
            || synthesis_domain_converts(
                scope.types(),
                &domain,
                &grammar,
                sealing_exec.bounds(),
                sealing_exec.storage(),
            )
            .map_err(|stop| vec![super::stage_exec::stop_refusal(&location, &stop)])?;
        if !converts {
            return Err(vec![SemanticCheckRefusal::ill_typed(
                &location,
                IllTypedCause::TypeMismatch,
            )]);
        }
        let candidate_type = match &plan {
            Some((plan, _)) => ValueType::Composite(plan.shape().plan().clone()),
            None => domain
                .checked_copy(sealing_exec.bounds(), sealing_exec.storage())
                .map_err(|stop| vec![super::stage_exec::stop_refusal(&location, &stop)])?,
        };
        let scope = plan.as_ref().map_or(scope, |(_, facts)| &facts.scope);
        let parameters = vec![(form.name.name.clone(), candidate_type)];
        let mut expression_context = ExpressionCheckContext {
            scope,
            signatures,
            limits,
            nodes: &mut nodes_used,
        };
        let (satisfies, slot_names, mut formed_units) = check_expression(
            &mut expression_context,
            &form.satisfies.expression,
            &parameters,
            Some(&ValueType::Boolean),
            &satisfies_location,
        )
        .map_err(|refusal| vec![refusal])?;
        let (objective, objective_slot_names) = if let Some(objective) = &form.objective {
            let (body, objective_slot_names, objective_units) = check_expression(
                &mut expression_context,
                &objective.expression.expression,
                &parameters,
                None,
                &objective_location,
            )
            .map_err(|refusal| vec![refusal])?;
            if !is_numeric(body.root().value_type()) {
                return Err(vec![SemanticCheckRefusal::ill_typed(
                    &objective_location,
                    IllTypedCause::TypeMismatch,
                )]);
            }
            formed_units.append(objective_units);
            (Some(body), objective_slot_names)
        } else {
            (None, Vec::new())
        };
        let (plan, plan_facts) = plan.unzip();
        checked.push(CheckedSynthesis {
            source_index: index,
            form: form.clone(),
            profile_identity: profile_selections
                .iter()
                .find(|profile| profile.selection.alias == form.profile.alias)
                .map(|profile| profile.selection.identity.clone()),
            grammar,
            domain,
            satisfies,
            objective,
            slot_names,
            objective_slot_names,
            formed_units,
            plan,
            plan_facts,
        });
    }
    Ok((checked, nodes_used))
}

/// Whether every candidate of the declared domain also fits the grammar type,
/// compared under `bounds` and `storage`.
///
/// # Errors
///
/// The kernel stop of a comparison.
#[implements("FSpec-FR-194-AC-9")]
pub fn synthesis_domain_converts(
    types: &TypeEnvironment,
    domain: &ValueType,
    grammar: &ValueType,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<bool, filament_exact::Stop> {
    super::refinement::conforms(
        types,
        domain,
        grammar,
        super::exact_ops::Exact::new(bounds, storage),
    )
}

/// Resolve source random declarations to operation parameter positions before
/// the plan-value schema is declared. The probabilistic checker validates the
/// same source declarations later in the package pass.
#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
fn random_parameter_positions(
    scope: &Scope,
    source: Option<&fsl_foundation::source::provenance::RawSourceRef>,
    declarations: &[super::ProbabilisticDeclaration],
) -> std::collections::BTreeMap<(filament_exact::EffectiveId, String), Vec<usize>> {
    let mut positions = std::collections::BTreeMap::new();
    for declaration in declarations {
        let super::ProbabilisticDeclaration::Random(random) = declaration else {
            continue;
        };
        let Some((operation_name, owner_segments)) = random.operation.segments.split_last() else {
            continue;
        };
        if owner_segments.is_empty() {
            continue;
        }
        let owner_name = owner_segments.join("::");
        let Some(owner) = scope.object_type_named(source, &owner_name) else {
            continue;
        };
        let Some(operation) = scope
            .operations()
            .declared_by(owner.clone())
            .iter()
            .find(|operation| operation.name() == operation_name)
        else {
            continue;
        };
        let Some(position) = operation
            .parameters()
            .iter()
            .position(|(name, _)| name == &random.parameter.name)
        else {
            continue;
        };
        positions
            .entry((owner, operation_name.clone()))
            .or_insert_with(Vec::new)
            .push(position);
    }
    for positions in positions.values_mut() {
        positions.sort_unstable();
        positions.dedup();
    }
    positions
}

/// The type `name` names in `unit`, which reads the package its own `model N`
/// binds (FR-480-AC-21).
fn named_type(
    scope: &Scope,
    unit: Option<&fsl_foundation::source::provenance::RawSourceRef>,
    name: &str,
    exact: super::exact_ops::Exact<'_>,
) -> Result<Option<ValueType>, filament_exact::Stop> {
    let [value_type] = scope.named_types(unit, name) else {
        return Ok(None);
    };
    value_type
        .checked_copy(exact.bounds(), exact.storage())
        .map(Some)
}

/// Whether `value_type` is a numeric type an objective may rank candidates by.
fn is_numeric(value_type: &ValueType) -> bool {
    matches!(
        value_type,
        ValueType::Integer
            | ValueType::Int(_)
            | ValueType::Rational(_)
            | ValueType::Decimal(_)
            | ValueType::Float(_)
            | ValueType::Quantity(_)
            | ValueType::BoundedQuantity(_)
            | ValueType::CarriedQuantity(_)
    )
}

struct ExpressionCheckContext<'a> {
    scope: &'a Scope,
    signatures: &'a Signatures,
    limits: super::CheckingLimits,
    nodes: &'a mut u64,
}

#[implements("FR-255-AC-41", "FR-255-AC-54")]
fn check_expression(
    context: &mut ExpressionCheckContext<'_>,
    expression: &fsl_forms::Expression,
    parameters: &[(String, ValueType)],
    expected: Option<&ValueType>,
    location: &Location,
) -> Result<(CheckedBody, Vec<String>, UnitTable), SemanticCheckRefusal> {
    let typer = Typer::new(
        context.scope,
        context.signatures,
        context.limits,
        context.nodes,
        fsl_forms::ClauseKind::Body,
    );
    let mut exec = super::stage_exec::StageExec::roomy();
    let mut diagnostics = DiagnosticSink::default();
    let mut scopes = ScopeStack::default();
    let mut typer = typer.with_context(CheckContext::new(
        context.scope,
        FamilyContractStageLimits {
            input_bytes: context.limits.input_bytes(),
            node_count: context.limits.nodes(),
        },
        &mut exec,
        &mut diagnostics,
        &mut scopes,
    ));
    super::bind_parameters(&mut typer, parameters, location)?;
    let body = typer.infer(expression, expected, location)?;
    if expected == Some(&ValueType::Boolean) && body.root().value_type() != &ValueType::Boolean {
        return Err(SemanticCheckRefusal {
            location: location.clone(),
            cause: Box::new(CheckCause::NonBooleanRoot),
        });
    }
    let slot_names = typer.slot_names().to_vec();
    Ok((body, slot_names, typer.into_formed_units()))
}

/// Return the first component of `value_type` whose value set is unbounded.
/// Composite traversal follows declared field/member order, and recursive
/// composites are refused at the first back edge. Lookups run under `exact`.
///
/// # Errors
///
/// The [`filament_exact::Stop`] of a lookup.
pub(crate) fn first_unbounded_component(
    types: &TypeEnvironment,
    value_type: &ValueType,
    exact: super::exact_ops::Exact<'_>,
) -> Result<Option<String>, filament_exact::Stop> {
    super::finite_domain::first_unbounded_component(
        types,
        value_type,
        super::finite_domain::DomainContext::ValueSynthesis,
        exact,
    )
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod tests {
    use super::first_unbounded_component;
    use crate::check::test_exact::{exact, identifier, node_key_of, option_of, type_environment};
    use filament_exact::{NodeKey, PathSegment, Presence, ValueType};
    use filament_semantic_value::declaration::TypeEnvironment;
    use filament_semantic_value::declaration::{
        CompositeDeclaration, CompositeShape, FieldDeclaration, UnionMemberDeclaration,
    };
    use ix_trace_rs::trace;

    #[test]
    #[trace("TC-2104", "FR-754-AC-2")]
    fn bounded_scalar_domains_are_finite_and_integer_is_not() {
        let types = TypeEnvironment::default();
        assert_eq!(
            first_unbounded_component(&types, &ValueType::Boolean, exact())
                .expect("within the fixture limits"),
            None
        );
        assert_eq!(
            first_unbounded_component(&types, &ValueType::Integer, exact())
                .expect("within the fixture limits"),
            Some("domain.Integer".to_owned())
        );
    }

    #[test]
    #[trace("TC-2104", "FR-754-AC-2")]
    fn reports_unbounded_record_component_and_recursive_union() {
        let record_key = key("Record");
        let recursive_key = key("Recursive");
        let types = type_environment(
            [
                CompositeDeclaration::new(
                    record_key.clone(),
                    "Record",
                    CompositeShape::Record(vec![FieldDeclaration::new(
                        "payload",
                        ValueType::String,
                        Presence::Required,
                    )]),
                ),
                CompositeDeclaration::new(
                    recursive_key.clone(),
                    "Recursive",
                    CompositeShape::Union(vec![UnionMemberDeclaration::resolved(
                        identifier("Next"),
                        vec![option_of(ValueType::Composite(recursive_key.clone()))],
                    )]),
                ),
            ],
            [],
        );

        assert_eq!(
            first_unbounded_component(&types, &ValueType::Composite(record_key), exact())
                .expect("within the fixture limits"),
            Some("domain.payload.String".to_owned())
        );
        assert_eq!(
            first_unbounded_component(&types, &ValueType::Composite(recursive_key), exact())
                .expect("within the fixture limits"),
            Some("domain.Next[0].some.recursive composite".to_owned())
        );
    }

    fn key(name: &str) -> NodeKey {
        node_key_of(
            "synthesis-tests",
            vec![PathSegment::Text(name.to_owned())],
            0,
        )
        .expect("a fixture key is valid")
    }
}
