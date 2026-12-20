// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-800 "The plan value": the S3 types of the plan a plan
//! synthesis's `satisfies` block and objective read.
//!
//! The declaration's name denotes a record with `length`, `final`, `initial`
//! and `steps`, plus `elapsed` for a timed model and `probability` for a
//! probabilistic model. A model state (`final`, `initial`, a step's `before` and
//! `after`) is a record of one collection per population of the model, each
//! element a record of that object type's attributes, and the attributes of
//! the grammar's object type itself, which read like the model object of the
//! grammar when the state holds exactly one. A step record carries `index`,
//! `operation` (a value of the model's operation enum `Alias::Op`),
//! `receiver` (a generated union of typed references), `arguments`, `before`,
//! `after` and an optional `outcome_ordinal`; timed steps also carry `delay`.
//!
//! Every type is declared in a copy of the unit's scope that only the plan
//! synthesis reads, so no declaration of the checked package changes.

use std::collections::{BTreeMap, BTreeSet};

use filament_exact::{
    CollectionKind, CollectionType, EffectiveId, Identifier, Integer, NodeKey,
    OriginalDeclarationKey, Presence, RationalDomain, Stop, UnitId, ValueType,
};
use filament_semantic_value::declaration::{
    CompositeDeclaration, CompositeShape, FieldDeclaration, UnionMemberDeclaration,
};
use filament_semantic_value::location::ExpressionLocation as Location;
use ix_trace_rs::implements;

use super::check::{EnumBinding, NamedScope};
use super::exact_ops::Exact;
use super::source_facts::PlanFacts;
use super::{CheckCause, Scope, SemanticCheckRefusal};
use crate::value::enumeration::{
    AdmittedEnumDeclaration, EnumDeclarationPreimage, EnumMemberPreimage,
};
use crate::value::node_path;
use crate::value::semantic_node::{NodeOwner, OwnerSelection, OwnerSubject};
use filament_checked::construct;
use filament_checked::model::plan::{CheckedPlan, PlanOperation, PlanPopulation};

mod package;
pub use package::{admit_package_plan, PackagePlanAdmissionFailure};

/// The package component of every node key of the plan value's types.
pub(crate) const PLAN_PACKAGE: &str = "filament.plan-value";

// Both plan readers use the authored probability field's exact canonical type.
fn plan_probability_denominator_limit() -> filament_exact::Integer {
    filament_exact::Integer::from(u64::MAX)
}

/// One operation a plan step may invoke.
fn unsupported(location: &Location) -> SemanticCheckRefusal {
    SemanticCheckRefusal {
        location: location.clone(),
        cause: Box::new(CheckCause::UnsupportedFeature {
            loci: vec![location.clone()],
        }),
    }
}

/// The plan-package key of `path`, minted under `exact`; `None` when the
/// path is no node path.
fn key(path: &[&str], exact: Exact<'_>) -> Result<Option<NodeKey>, Stop> {
    let minted = node_path::plan_path(path, exact.bounds()).and_then(|path| {
        node_path::node_key(PLAN_PACKAGE, path, 0, exact.bounds(), exact.storage())
    });
    match minted {
        Ok(key) => Ok(Some(key)),
        Err(Stop::Semantic(filament_exact::SemanticStop::NodeKey(_))) => Ok(None),
        Err(stop) => Err(stop),
    }
}

/// The plan-package key of `path`: a malformed path is unsupported at
/// `location`, a stop is refused there.
fn plan_key(
    path: &[&str],
    location: &Location,
    exact: Exact<'_>,
) -> Result<NodeKey, SemanticCheckRefusal> {
    key(path, exact)
        .map_err(|stop| stopped(location, &stop))?
        .ok_or_else(|| unsupported(location))
}

/// Whether a step's `arguments` record can carry a parameter of
/// `value_type`, preserving the native runtime's admitted value.
fn carried(value_type: &ValueType) -> bool {
    matches!(
        value_type,
        ValueType::Boolean | ValueType::Int(_) | ValueType::Reference(_) | ValueType::Enum(_)
    )
}

/// Find unbounded argument components without treating a state-relative
/// reference domain as an unbounded value-synthesis population.
fn unbounded_parameter(
    types: &filament_semantic_value::declaration::TypeEnvironment,
    value_type: &ValueType,
    exact: super::exact_ops::Exact<'_>,
) -> Result<Option<String>, filament_exact::Stop> {
    super::finite_domain::first_unbounded_component(
        types,
        value_type,
        super::finite_domain::DomainContext::PlanParameter,
        exact,
    )
}

/// FR-800 "Steps and arguments": `arguments` has one field per parameter. A
/// field every operation takes, with the plan choosing its value, is present
/// in every step, so it reads at its own type; any other is optional.
/// One `Receiver<n>` union case for each distinct declaring type, in
/// operation declaration order.
fn receiver_cases(operations: &[PlanOperation]) -> Vec<(EffectiveId, String)> {
    let mut cases: Vec<(EffectiveId, String)> = Vec::new();
    for operation in operations {
        if !cases.iter().any(|(ty, _)| ty == operation.declaring()) {
            cases.push((
                operation.declaring().clone(),
                format!("Receiver{}", cases.len()),
            ));
        }
    }
    cases
}

#[implements("FSpec-FR-800-AC-1")]
fn argument_presence(operations: &[PlanOperation], randoms: &[Vec<usize>], name: &str) -> Presence {
    let always = operations.iter().zip(randoms).all(|(operation, random)| {
        operation
            .parameters()
            .iter()
            .position(|(parameter, _)| parameter == name)
            .is_some_and(|position| !random.contains(&position))
    });
    if always {
        Presence::Required
    } else {
        Presence::Optional
    }
}

/// Each carried argument field and its type, copied under `exact`.
fn argument_fields(
    operations: &[PlanOperation],
    exact: Exact<'_>,
) -> Result<Vec<(String, ValueType)>, Stop> {
    let mut seen: BTreeMap<&str, Option<&ValueType>> = BTreeMap::new();
    let mut order: Vec<&str> = Vec::new();
    for operation in operations {
        for (name, value_type) in operation.parameters() {
            match seen.get(name.as_str()) {
                None => {
                    seen.insert(name, carried(value_type).then_some(value_type));
                    order.push(name);
                }
                Some(Some(first)) if *first != value_type => {
                    seen.insert(name, None);
                }
                Some(_) => {}
            }
        }
    }
    let mut fields = Vec::new();
    for name in order {
        if let Some(value_type) = seen.get(name).copied().flatten() {
            fields.push((
                name.to_owned(),
                value_type.checked_copy(exact.bounds(), exact.storage())?,
            ));
        }
    }
    Ok(fields)
}

/// Declare the plan value of the synthesis `form` over the object type
/// `grammar` in a copy of `scope`.
///
/// # Errors
/// [`CheckCause::UnsupportedFeature`] at `location` when the unit's type
/// environment cannot take the declarations.
#[implements("FR-663-AC-4")]
#[implements("FR-1036-AC-2", "FSpec-FR-322-AC-467")]
#[ix_trace_rs::string_edge]
#[implements(
    "FSpec-FR-808-AC-1",
    "FSpec-FR-808-AC-2",
    "FSpec-FR-808-AC-3",
    "FSpec-FR-809-AC-1",
    "FSpec-FR-809-AC-2"
)]
#[implements("FR-400-AC-74")]
pub(crate) fn declare(
    scope: &Scope,
    context: PlanValueContext<'_>,
) -> Result<(CheckedPlan, PlanFacts), SemanticCheckRefusal> {
    let PlanValueContext {
        named,
        form,
        grammar,
        random_parameters,
        time_source,
        source,
        package_name,
        location,
        exact,
    } = context;
    let stop = |stop: Stop| stopped(location, &stop);
    let copy = |value_type: &ValueType| {
        value_type
            .checked_copy(exact.bounds(), exact.storage())
            .map_err(stop)
    };
    let sequence_of = |element: ValueType| {
        ValueType::collection(
            CollectionType::new(CollectionKind::Sequence, element, None),
            exact.bounds(),
            exact.storage(),
        )
        .map_err(stop)
    };
    let pending_time_source = time_source.map(|(index, _)| index);
    let time_source = time_source.map(|(_, source)| source);
    let types = scope.types();
    let synthesis = form.name.name.as_str();
    let alias = form
        .grammar
        .name
        .rsplit_once("::")
        .map(|(alias, _)| alias.to_owned());

    let populations: Vec<PlanPopulation> = alias
        .as_deref()
        .map(|alias| {
            named
                .populations
                .iter()
                .filter_map(|population| {
                    let field = population
                        .name
                        .strip_prefix(alias)?
                        .strip_prefix("::")?
                        .to_owned();
                    Some(construct::plan_population(
                        field,
                        population.key.clone(),
                        population.domain.object().clone(),
                    ))
                })
                .collect()
        })
        .unwrap_or_default();

    let mut composites = Vec::new();
    let mut objects = BTreeMap::new();
    let mut needed: BTreeSet<EffectiveId> = populations
        .iter()
        .map(|population| population.object().clone())
        .collect();
    needed.insert(grammar.clone());
    for object in &needed {
        let declaration = types
            .object_type(object.clone())
            .ok_or_else(|| unsupported(location))?;
        let attributes = types
            .attributes(object.clone())
            .ok_or_else(|| unsupported(location))?;
        let record = plan_key(&[synthesis, "object", declaration.name()], location, exact)?;
        let fields = attributes
            .iter()
            .map(|attribute| {
                Ok(FieldDeclaration::new(
                    attribute.field().name(),
                    copy(attribute.field().value_type())?,
                    attribute.field().presence(),
                ))
            })
            .collect::<Result<Vec<_>, SemanticCheckRefusal>>()?;
        composites.push(CompositeDeclaration::new(
            record.clone(),
            declaration.name(),
            CompositeShape::Record(fields),
        ));
        objects.insert(object.clone(), record);
    }

    // The state record: one collection per population, then the grammar's
    // own attributes.
    let mut state_fields = Vec::new();
    let mut taken = BTreeSet::new();
    for population in &populations {
        let record = objects
            .get(population.object())
            .ok_or_else(|| unsupported(location))?;
        if !taken.insert(population.field().to_owned()) {
            continue;
        }
        state_fields.push(FieldDeclaration::new(
            population.field().to_owned(),
            sequence_of(ValueType::Composite(record.clone()))?,
            Presence::Required,
        ));
    }
    let mut inline = Vec::new();
    if let Some(attributes) = types.attributes(grammar.clone()) {
        for attribute in attributes.iter() {
            let field = attribute.field();
            if taken.insert(field.name().to_owned()) {
                inline.push(field.name().to_owned());
                state_fields.push(FieldDeclaration::new(
                    field.name(),
                    copy(field.value_type())?,
                    field.presence(),
                ));
            }
        }
    }
    let state = plan_key(&[synthesis, "state"], location, exact)?;
    composites.push(CompositeDeclaration::new(
        state.clone(),
        "state",
        CompositeShape::Record(state_fields),
    ));

    // The selected model's original operation declaration order is also the
    // planner's canonical step order; unrelated selected models contribute none.
    let mut operations = Vec::new();
    let mut randoms: Vec<Vec<usize>> = Vec::new();
    let mut cases = Vec::new();
    let mut arguments_seen = BTreeMap::new();
    for (model, declaring, name) in &named.plan_operations {
        if Some(model.as_str()) != alias.as_deref() {
            continue;
        }
        let operation = scope
            .operations()
            .declared_by(declaring.clone())
            .iter()
            .find(|operation| operation.name() == name)
            .ok_or_else(|| unsupported(location))?;
        for (parameter, value_type) in operation.parameters() {
            // Assembly already wraps optional X in Option<X>. Shared record
            // fields compare that normalized value/presence contract, not
            // the native invocation's separate argument-omission flag.
            let optional = matches!(value_type, ValueType::Option(_));
            if let Some((first_type, first_optional, first_operation)) =
                arguments_seen.get(parameter)
            {
                if *first_type != value_type || *first_optional != optional {
                    return Err(SemanticCheckRefusal {
                        location: location.clone(),
                        cause: Box::new(CheckCause::PlanUnsupported {
                            form: format!(
                                "parameter {parameter} has conflicting types or declared presence in operations {first_operation} and {name}"
                            ),
                            span: form.grammar.span,
                        }),
                    });
                }
            } else {
                arguments_seen.insert(parameter.clone(), (value_type, optional, name.clone()));
            }
        }
    }
    for (model, declaring, name) in &named.plan_operations {
        if Some(model.as_str()) != alias.as_deref() {
            continue;
        }
        let operation = scope
            .operations()
            .declared_by(declaring.clone())
            .iter()
            .find(|operation| operation.name() == name)
            .ok_or_else(|| unsupported(location))?;
        for (position, (parameter, value_type)) in operation.parameters().iter().enumerate() {
            if let Some(component) =
                unbounded_parameter(scope.types(), value_type, exact).map_err(stop)?
            {
                let origin = named
                    .plan_parameter_origins
                    .get(&(declaring.clone(), name.clone(), parameter.clone()))
                    .and_then(|origin| {
                        let (path, artifact, span) =
                            super::refusal::imported_source_location(origin)?;
                        Some(Box::new(super::refusal::PlanParameterOrigin {
                            artifact: artifact.to_owned(),
                            path: path.to_owned(),
                            span,
                            original: origin.clone(),
                        }))
                    });
                return Err(SemanticCheckRefusal {
                    location: location.clone(),
                    cause: Box::new(CheckCause::PlanUnboundedParameter {
                        operation: name.clone(),
                        parameter: parameter.clone(),
                        component,
                        origin,
                    }),
                });
            }
            let reason = if operation.parameter_is_optional(position) {
                Some(format!(
                    "optional parameter {parameter} of operation {name}"
                ))
            } else if !carried(value_type) {
                let spelled = crate::model::spelling::structural_spelling(
                    value_type,
                    exact.bounds(),
                    exact.storage(),
                )
                .map_err(stop)?;
                Some(format!(
                    "operation {name} parameter {parameter} of type {spelled}; source planning currently carries Boolean, finite Int, Reference and enum parameters"
                ))
            } else {
                None
            };
            if let Some(reason) = reason {
                return Err(SemanticCheckRefusal {
                    location: location.clone(),
                    cause: Box::new(CheckCause::PlanUnsupported {
                        form: reason,
                        span: form.grammar.span,
                    }),
                });
            }
        }
        if !operation.effect().creates.is_empty() {
            return Err(SemanticCheckRefusal {
                location: location.clone(),
                cause: Box::new(CheckCause::PlanUnsupported {
                    form: format!(
                        "object creation by operation {name} needs a finite planning key universe"
                    ),
                    span: form.grammar.span,
                }),
            });
        }
        if !cases.contains(name) {
            cases.push(name.clone());
        }
        operations.push(construct::plan_operation(
            declaring.clone(),
            name.clone(),
            super::declaration_copy::parameters(
                operation.parameters(),
                exact.bounds(),
                exact.storage(),
            )
            .map_err(stop)?,
        ));
        randoms.push(
            random_parameters
                .get(&(declaring.clone(), name.clone()))
                .cloned()
                .unwrap_or_default(),
        );
    }
    let enum_name = match &alias {
        Some(alias) => format!("{alias}::Op"),
        None => "Op".to_owned(),
    };
    let operation_enum = operation_enum(&enum_name, synthesis, cases, source, package_name, exact)
        .map_err(|stop| stopped(location, &stop))?
        .ok_or_else(|| unsupported(location))?;

    let receiver_cases = receiver_cases(&operations);
    let receiver_union = (!receiver_cases.is_empty())
        .then(|| plan_key(&[synthesis, "receiver"], location, exact))
        .transpose()?;
    let receiver_type = if let Some(handle) = &receiver_union {
        let members = receiver_cases
            .iter()
            .map(|(ty, case)| {
                Ok(UnionMemberDeclaration::resolved(
                    Identifier::construct(case.clone(), exact.bounds(), exact.storage())
                        .map_err(stop)?,
                    vec![ValueType::Reference(ty.clone())],
                ))
            })
            .collect::<Result<Vec<_>, SemanticCheckRefusal>>()?;
        composites.push(CompositeDeclaration::new(
            handle.clone(),
            format!("{synthesis}::receiver"),
            CompositeShape::Union(members),
        ));
        Some(ValueType::Composite(handle.clone()))
    } else {
        None
    };

    let argument_fields = argument_fields(&operations, exact).map_err(stop)?;
    let arguments = plan_key(&[synthesis, "arguments"], location, exact)?;
    composites.push(CompositeDeclaration::new(
        arguments.clone(),
        "arguments",
        CompositeShape::Record(
            argument_fields
                .iter()
                .map(|(name, value_type)| {
                    let presence = argument_presence(&operations, &randoms, name);
                    Ok(FieldDeclaration::new(
                        name.as_str(),
                        copy(value_type)?,
                        presence,
                    ))
                })
                .collect::<Result<Vec<_>, SemanticCheckRefusal>>()?,
        ),
    ));
    let step = plan_key(&[synthesis, "step"], location, exact)?;
    let mut step_fields = vec![
        FieldDeclaration::new("index", ValueType::Integer, Presence::Required),
        FieldDeclaration::new(
            "operation",
            ValueType::Enum(operation_enum.shape()),
            Presence::Required,
        ),
        FieldDeclaration::new("outcome_ordinal", ValueType::Integer, Presence::Optional),
        FieldDeclaration::new(
            "arguments",
            ValueType::Composite(arguments.clone()),
            Presence::Required,
        ),
        FieldDeclaration::new(
            "before",
            ValueType::Composite(state.clone()),
            Presence::Required,
        ),
        FieldDeclaration::new(
            "after",
            ValueType::Composite(state.clone()),
            Presence::Required,
        ),
    ];
    if let Some(receiver) = &receiver_type {
        step_fields.insert(
            2,
            FieldDeclaration::new("receiver", copy(receiver)?, Presence::Required),
        );
    }
    if let Some(time_source) = time_source {
        step_fields.push(FieldDeclaration::new(
            "delay",
            ValueType::Quantity(UnitId::Declared(time_source.unit_node.clone())),
            Presence::Required,
        ));
    }
    composites.push(CompositeDeclaration::new(
        step.clone(),
        "step",
        CompositeShape::Record(step_fields),
    ));
    let plan = plan_key(&[synthesis, "plan"], location, exact)?;
    let probability = if randoms.iter().any(|random| !random.is_empty()) {
        Some(plan_key(
            &[synthesis, "plan", "probability"],
            location,
            exact,
        )?)
    } else {
        None
    };
    let mut plan_fields = vec![
        FieldDeclaration::new("length", ValueType::Integer, Presence::Required),
        FieldDeclaration::new(
            "final",
            ValueType::Composite(state.clone()),
            Presence::Required,
        ),
        FieldDeclaration::new(
            "initial",
            ValueType::Composite(state.clone()),
            Presence::Required,
        ),
        FieldDeclaration::new(
            "steps",
            sequence_of(ValueType::Composite(step.clone()))?,
            Presence::Required,
        ),
    ];
    if let Some(time_source) = time_source {
        plan_fields.push(FieldDeclaration::new(
            "elapsed",
            ValueType::Quantity(UnitId::Declared(time_source.unit_node.clone())),
            Presence::Required,
        ));
    }
    if probability.is_some() {
        let probability_type = ValueType::Rational(
            rational_domain(
                (Integer::zero(), Integer::one()),
                (Integer::one(), plan_probability_denominator_limit()),
                exact,
            )
            .map_err(stop)?,
        );
        plan_fields.push(FieldDeclaration::new(
            "probability",
            probability_type,
            Presence::Required,
        ));
    }
    composites.push(CompositeDeclaration::new(
        plan.clone(),
        "plan",
        CompositeShape::Record(plan_fields),
    ));

    let scope = scope
        .with_plan_types(
            composites,
            operation_enum.clone(),
            exact.bounds(),
            exact.storage(),
        )
        .map_err(|stop| stopped(location, &stop))?
        .ok_or_else(|| unsupported(location))?;
    let shape = construct::plan_shape(
        plan,
        state,
        step,
        arguments,
        receiver_type,
        receiver_union,
        receiver_cases,
        grammar.clone(),
        inline,
        objects,
        populations,
        operations,
        argument_fields,
    );
    Ok((
        construct::checked_plan(shape),
        PlanFacts {
            probability,
            hybrid: false,
            operation_enum,
            time_source: None,
            pending_time_source,
            random_parameters: randoms,
            scope,
        },
    ))
}

/// The rational domain `numerator / denominator` over the two closed
/// intervals, built under `exact`.
fn rational_domain(
    (numerator_lower, numerator_upper): (Integer, Integer),
    (denominator_lower, denominator_upper): (Integer, Integer),
    exact: Exact<'_>,
) -> Result<RationalDomain, Stop> {
    RationalDomain::construct(
        exact.interval(numerator_lower, numerator_upper)?,
        exact.interval(denominator_lower, denominator_upper)?,
        exact.bounds(),
        exact.storage(),
    )
}

/// Inputs from synthesis checking used to declare one checked plan value.
pub(crate) struct PlanValueContext<'a> {
    pub(crate) named: &'a NamedScope,
    pub(crate) form: &'a fsl_forms::SynthesisForm,
    pub(crate) grammar: &'a EffectiveId,
    pub(crate) random_parameters: &'a BTreeMap<(EffectiveId, String), Vec<usize>>,
    pub(crate) time_source: Option<(usize, &'a super::temporal_clause::ModelTimeSource)>,
    pub(crate) source: &'a fsl_foundation::source::provenance::RawSourceRef,
    pub(crate) package_name: &'a str,
    pub(crate) location: &'a Location,
    /// The bounds and storage the plan's declarations are admitted under.
    pub(crate) exact: super::exact_ops::Exact<'a>,
}

/// Declare the generated plan record for a hybrid grammar (FSpec FR-819).
/// Hybrid plans carry a mode at each boundary and an exact dwell at each
/// transition; they do not have the object populations or operation records
/// of a state-model plan.
#[implements("FR-1021-AC-3")]
#[implements("FR-1036-AC-2", "FSpec-FR-322-AC-467")]
pub(crate) fn declare_hybrid(
    scope: &Scope,
    form: &fsl_forms::SynthesisForm,
    hybrid: &fsl_forms::HybridForm,
    source: &fsl_foundation::source::provenance::RawSourceRef,
    package_name: &str,
    location: &Location,
    exact: super::exact_ops::Exact<'_>,
) -> Result<(CheckedPlan, PlanFacts), SemanticCheckRefusal> {
    let synthesis = form.name.name.as_str();
    let mut cases = hybrid
        .modes
        .iter()
        .map(|mode| mode.name.name.clone())
        .collect::<Vec<_>>();
    cases.sort();
    cases.dedup();
    let mode_name = format!("{}::Mode", hybrid.name.name);
    let mode_enum = operation_enum(&mode_name, synthesis, cases, source, package_name, exact)
        .map_err(|stop| stopped(location, &stop))?
        .ok_or_else(|| unsupported(location))?;

    let stop = |stop: Stop| stopped(location, &stop);
    let state = plan_key(&[synthesis, "hybrid", "state"], location, exact)?;
    let step = plan_key(&[synthesis, "hybrid", "step"], location, exact)?;
    let plan = plan_key(&[synthesis, "hybrid", "plan"], location, exact)?;
    let composites = vec![
        CompositeDeclaration::new(
            state.clone(),
            format!("{synthesis}::hybrid::state"),
            CompositeShape::Record(vec![FieldDeclaration::new(
                "mode",
                ValueType::Enum(mode_enum.shape()),
                Presence::Required,
            )]),
        ),
        CompositeDeclaration::new(
            step.clone(),
            format!("{synthesis}::hybrid::step"),
            CompositeShape::Record(vec![
                FieldDeclaration::new(
                    "delay",
                    ValueType::Rational(
                        rational_domain(
                            (Integer::from(0_i64), Integer::from(i64::MAX)),
                            (Integer::from(1_i64), Integer::from(i64::MAX)),
                            exact,
                        )
                        .map_err(stop)?,
                    ),
                    Presence::Required,
                ),
                FieldDeclaration::new(
                    "target",
                    ValueType::Enum(mode_enum.shape()),
                    Presence::Required,
                ),
            ]),
        ),
        CompositeDeclaration::new(
            plan.clone(),
            format!("{synthesis}::hybrid::plan"),
            CompositeShape::Record(vec![
                FieldDeclaration::new("length", ValueType::Integer, Presence::Required),
                FieldDeclaration::new(
                    "final",
                    ValueType::Composite(state.clone()),
                    Presence::Required,
                ),
                FieldDeclaration::new(
                    "initial",
                    ValueType::Composite(state.clone()),
                    Presence::Required,
                ),
                FieldDeclaration::new(
                    "steps",
                    ValueType::collection(
                        CollectionType::new(
                            CollectionKind::Sequence,
                            ValueType::Composite(step.clone()),
                            None,
                        ),
                        exact.bounds(),
                        exact.storage(),
                    )
                    .map_err(stop)?,
                    Presence::Required,
                ),
            ]),
        ),
    ];
    let scope = scope
        .with_plan_types(
            composites,
            mode_enum.clone(),
            exact.bounds(),
            exact.storage(),
        )
        .map_err(|stop| stopped(location, &stop))?
        .ok_or_else(|| unsupported(location))?;
    let shape = construct::plan_shape(
        plan,
        state,
        step,
        plan_key(&[synthesis, "hybrid", "arguments"], location, exact)?,
        None,
        None,
        Vec::new(),
        EffectiveId::construct(
            None,
            OriginalDeclarationKey::construct(
                PLAN_PACKAGE.to_owned(),
                format!("{synthesis}::hybrid::grammar"),
                exact.bounds(),
                exact.storage(),
            )
            .map_err(stop)?,
            exact.bounds(),
            exact.storage(),
        )
        .map_err(stop)?,
        Vec::new(),
        BTreeMap::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
    );
    Ok((
        construct::checked_plan(shape),
        PlanFacts {
            probability: None,
            hybrid: true,
            operation_enum: mode_enum,
            time_source: None,
            pending_time_source: None,
            random_parameters: Vec::new(),
            scope,
        },
    ))
}

/// The unordered enum `name` over `cases`, admitted under the authored
/// source owner and qualified by the synthesis declaration.
fn operation_enum(
    name: &str,
    synthesis: &str,
    mut cases: Vec<String>,
    source: &fsl_foundation::source::provenance::RawSourceRef,
    package_name: &str,
    exact: super::exact_ops::Exact<'_>,
) -> Result<Option<EnumBinding>, filament_exact::Stop> {
    let (bounds, storage) = (exact.bounds(), exact.storage());
    // FR141: unordered nominal enum members are case-sorted. Invocation
    // order remains the separate PlanShape.operations declaration order.
    cases.sort();
    let subject = OwnerSubject::new(source.authority(), source.identity(), package_name);
    let owners = OwnerSelection::new([NodeOwner::Source(subject.clone())]);
    let Some(preimage) = admitted(EnumDeclarationPreimage::new(
        NodeOwner::Source(subject),
        std::iter::once(synthesis)
            .chain(name.split("::"))
            .map(str::to_owned)
            .collect(),
        false,
        cases.clone(),
        bounds,
        storage,
    ))?
    else {
        return Ok(None);
    };
    let key = preimage.key(bounds, storage)?;
    let Some(declaration) = admitted(AdmittedEnumDeclaration::admit(
        preimage,
        key.clone(),
        &owners,
        bounds,
        storage,
    ))?
    else {
        return Ok(None);
    };
    let mut members = Vec::with_capacity(cases.len());
    for case in cases {
        let Some(member) = admitted(EnumMemberPreimage::new(key.clone(), case, bounds, storage))?
        else {
            return Ok(None);
        };
        let member_key = member.key(bounds, storage)?;
        let Some(value) = admitted(declaration.admit_member(&member, member_key, bounds, storage))?
        else {
            return Ok(None);
        };
        members.push(value);
    }
    EnumBinding::new(name.to_owned(), declaration, members, bounds, storage).map(Some)
}

/// An admitted nominal value, `None` for a refused preimage, or the kernel's
/// stop.
fn admitted<T>(
    admission: Result<T, crate::value::semantic_node::NominalRefusal>,
) -> Result<Option<T>, filament_exact::Stop> {
    match admission {
        Ok(value) => Ok(Some(value)),
        Err(crate::value::semantic_node::NominalRefusal::Graph(_)) => Ok(None),
        Err(crate::value::semantic_node::NominalRefusal::Stopped(stop)) => Err(stop),
    }
}

/// The refusal of a kernel stop met while declaring a plan value.
fn stopped(location: &Location, stop: &filament_exact::Stop) -> SemanticCheckRefusal {
    super::stage_exec::stop_refusal(location, stop)
}

#[cfg(test)]
mod key_tests {
    use filament_exact::{NodeKey, PathSegment};

    use super::super::exact_ops::Exact;
    use super::super::stage_exec::StageExec;
    use super::{key, PLAN_PACKAGE};

    /// A plan node keys as its text segments under the plan package, ordinal
    /// 0; the producer's own output is compared with a hand-written key.
    #[test]
    fn a_plan_key_is_its_text_segments() {
        let exec = StageExec::roomy();
        let (bounds, storage) = (exec.bounds(), exec.storage());
        let expected = NodeKey::construct(
            PLAN_PACKAGE.to_owned(),
            vec![
                PathSegment::Text("a".to_owned()),
                PathSegment::Text("b".to_owned()),
            ],
            0,
            bounds,
            storage,
        )
        .unwrap();
        assert_eq!(
            key(&["a", "b"], Exact::new(bounds, storage)).unwrap(),
            Some(expected)
        );
    }
}
