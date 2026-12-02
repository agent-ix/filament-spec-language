// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-800 "The plan value": the S3 types of the plan a plan
//! synthesis's `satisfies` block and objective read.
//!
//! The declaration's name denotes a record with `length`, `final`, `initial`
//! and `steps`, plus `elapsed` for a timed model. A model state (`final`, `initial`, a step's `before` and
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

use filament_checked::key::DeclarationKey;
use filament_exact::{
    CollectionKind, CollectionType, EffectiveId, Identifier, Integer, IntegerInterval, NodeKey,
    OriginalDeclarationKey, Presence, RationalDomain, ValueType,
};
use filament_semantic_value::declaration::{
    CompositeDeclaration, CompositeShape, FieldDeclaration, UnionMemberDeclaration,
};
use filament_semantic_value::location::ExpressionLocation as Location;
use ix_trace_rs::implements;

use super::check::{EnumBinding, NamedScope};
use super::node_path;
use super::{CheckCause, Scope, SemanticCheckRefusal};
use crate::value::enumeration::{
    AdmittedEnumDeclaration, EnumDeclarationPreimage, EnumMemberPreimage,
};
use crate::value::semantic_node::{NodeOwner, OwnerSelection, OwnerSubject};

/// The package component of every node key of the plan value's types.
pub(crate) const PLAN_PACKAGE: &str = "filament.plan-value";

/// One operation a plan step may invoke.
#[derive(Clone, Debug)]
pub struct PlanOperation {
    /// The object type declaring the operation.
    pub declaring: EffectiveId,
    /// The operation's name.
    pub name: String,
    /// Every declared parameter, in declaration order; those whose type a
    /// step record's `arguments` can carry are `argument_fields`.
    pub parameters: Vec<(String, ValueType)>,
    /// Positions of parameters drawn by the model rather than selected by
    /// the plan (FSpec FR-809).
    pub random_parameters: Vec<usize>,
}

/// One population of the plan's model: the `state` record's collection field
/// that lists its objects.
#[derive(Clone, Debug)]
pub struct PlanPopulation {
    /// The field of the state record: the population's own name.
    pub field: String,
    /// The population's declaration key, which a model state keys it by.
    pub key: DeclarationKey,
    /// The canonical member object type of the population.
    pub object: EffectiveId,
}

/// The declarations of one plan synthesis's plan value.
#[derive(Clone, Debug)]
pub struct PlanShape {
    /// The plan record: `length`, `final`, `initial`, `steps`.
    pub plan: NodeKey,
    /// The plan's exact goal probability.
    pub probability: NodeKey,
    /// The model state record.
    pub state: NodeKey,
    /// The step record: index, operation, receiver, optional outcome ordinal,
    /// arguments and the adjacent states.
    pub step: NodeKey,
    /// The `arguments` record of a step.
    pub arguments: NodeKey,
    /// Generated union of the distinct declared receiver reference types.
    pub receiver_type: Option<ValueType>,
    /// Generated union handle and its case-to-reference-type mapping.
    pub receiver_union: Option<NodeKey>,
    /// Receiver union cases in deterministic operation declaration order.
    pub receiver_cases: Vec<(EffectiveId, String)>,
    /// The grammar's object type, whose attributes a state record carries
    /// directly.
    pub grammar: EffectiveId,
    /// Whether this is FR-819's hybrid schedule record rather than a
    /// state-model plan (FR-800).
    pub hybrid: bool,
    /// The attribute names of the grammar's object type a state record
    /// carries directly.
    pub inline: Vec<String>,
    /// The record of each object type a population lists.
    pub objects: BTreeMap<EffectiveId, NodeKey>,
    /// The populations of the model, in the order the state record lists
    /// them.
    pub populations: Vec<PlanPopulation>,
    /// The operations a step may invoke, in declaration order (FSpec
    /// FR-804).
    pub operations: Vec<PlanOperation>,
    /// The `Alias::Op` enum: one case per operation name.
    pub operation_enum: EnumBinding,
    /// The model's time source, when this plan is timed (FR-808).
    pub time_source: Option<super::temporal_clause::ModelTimeSource>,
    argument_fields: Vec<(String, ValueType)>,
}

impl PlanShape {
    /// The record fields of `arguments` and the type each carries: the
    /// parameters of every operation that name one type everywhere.
    pub fn argument_fields(&self) -> &[(String, ValueType)] {
        &self.argument_fields
    }
}

/// A plan synthesis's plan value and the scope that declares it.
#[derive(Clone, Debug)]
pub struct CheckedPlan {
    pub(crate) shape: PlanShape,
    pub(crate) scope: Scope,
}

impl CheckedPlan {
    /// The plan value's declarations.
    pub fn shape(&self) -> &PlanShape {
        &self.shape
    }

    /// The unit's scope with the plan value's types declared: the scope the
    /// checked expressions evaluate under.
    pub fn scope(&self) -> &Scope {
        &self.scope
    }
}

fn unsupported(location: &Location) -> SemanticCheckRefusal {
    SemanticCheckRefusal {
        location: location.clone(),
        cause: Box::new(CheckCause::UnsupportedFeature {
            loci: vec![location.clone()],
        }),
    }
}

fn key(path: &[&str]) -> Option<NodeKey> {
    let path = node_path::plan_path(path).ok()?;
    node_path::node_key(PLAN_PACKAGE, path, 0).ok()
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
) -> Option<String> {
    super::finite_domain::first_unbounded_component(
        types,
        value_type,
        super::finite_domain::DomainContext::PlanParameter,
    )
}

fn argument_fields(operations: &[PlanOperation]) -> Vec<(String, ValueType)> {
    let mut seen: BTreeMap<&str, Option<&ValueType>> = BTreeMap::new();
    let mut order: Vec<&str> = Vec::new();
    for operation in operations {
        for (name, value_type) in &operation.parameters {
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
    order
        .into_iter()
        .filter_map(|name| Some((name.to_owned(), seen.get(name).copied().flatten()?.clone())))
        .collect()
}

/// Declare the plan value of the synthesis `form` over the object type
/// `grammar` in a copy of `scope`.
///
/// # Errors
/// [`CheckCause::UnsupportedFeature`] at `location` when the unit's type
/// environment cannot take the declarations.
#[ix_trace_rs::string_edge]
#[implements(
    "FSpec-FR-808-AC-1",
    "FSpec-FR-808-AC-2",
    "FSpec-FR-808-AC-3",
    "FSpec-FR-809-AC-1",
    "FSpec-FR-809-AC-2"
)]
pub(crate) fn declare(
    scope: &Scope,
    context: PlanValueContext<'_>,
) -> Result<CheckedPlan, SemanticCheckRefusal> {
    let PlanValueContext {
        named,
        form,
        grammar,
        random_parameters,
        time_source,
        source,
        package_name,
        location,
    } = context;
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
                    Some(PlanPopulation {
                        field,
                        key: population.key.clone(),
                        object: population.domain.object.clone(),
                    })
                })
                .collect()
        })
        .unwrap_or_default();

    let mut composites = Vec::new();
    let mut objects = BTreeMap::new();
    let mut needed: BTreeSet<EffectiveId> = populations
        .iter()
        .map(|population| population.object.clone())
        .collect();
    needed.insert(grammar.clone());
    for object in &needed {
        let declaration = types
            .object_type(object.clone())
            .ok_or_else(|| unsupported(location))?;
        let attributes = types
            .attributes(object.clone())
            .ok_or_else(|| unsupported(location))?;
        let record =
            key(&[synthesis, "object", declaration.name()]).ok_or_else(|| unsupported(location))?;
        let fields = attributes
            .iter()
            .map(|attribute| {
                FieldDeclaration::new(
                    attribute.field().name(),
                    attribute.field().value_type().clone(),
                    attribute.field().presence(),
                )
            })
            .collect();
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
            .get(&population.object)
            .ok_or_else(|| unsupported(location))?;
        if !taken.insert(population.field.clone()) {
            continue;
        }
        state_fields.push(FieldDeclaration::new(
            population.field.clone(),
            ValueType::collection(CollectionType::new(
                CollectionKind::Sequence,
                ValueType::Composite(record.clone()),
                None,
            )),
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
                    field.value_type().clone(),
                    field.presence(),
                ));
            }
        }
    }
    let state = key(&[synthesis, "state"]).ok_or_else(|| unsupported(location))?;
    composites.push(CompositeDeclaration::new(
        state.clone(),
        "state",
        CompositeShape::Record(state_fields),
    ));

    // The selected model's original operation declaration order is also the
    // planner's canonical step order; unrelated selected models contribute none.
    let mut operations = Vec::new();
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
                if first_type != value_type || *first_optional != optional {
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
                arguments_seen.insert(
                    parameter.clone(),
                    (value_type.clone(), optional, name.clone()),
                );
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
            if let Some(component) = unbounded_parameter(scope.types(), value_type) {
                let origin = named
                    .plan_parameter_origins
                    .get(&(declaring.clone(), name.clone(), parameter.clone()))
                    .and_then(|origin| {
                        let source = origin.get("source")?;
                        let path = source.get("path")?.as_str()?;
                        let artifact = source.get("sourceIdentity")?.as_str()?;
                        let point = |line, column| {
                            Some(fsl_foundation::SourcePoint {
                                line: core::num::NonZeroU64::new(source.get(line)?.as_u64()?)?,
                                column: core::num::NonZeroU64::new(source.get(column)?.as_u64()?)?,
                            })
                        };
                        let start = point("startLine", "startColumn")?;
                        let end = point("endLine", "endColumn").unwrap_or(start);
                        Some(Box::new(super::refusal::PlanParameterOrigin {
                            artifact: artifact.to_owned(),
                            path: path.to_owned(),
                            span: fsl_foundation::SourceCoordinates { start, end },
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
                Some(format!(
                    "operation {name} parameter {parameter} of type {value_type:?}; source planning currently carries Boolean, finite Int, Reference and enum parameters"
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
        operations.push(PlanOperation {
            declaring: declaring.clone(),
            name: name.clone(),
            parameters: operation.parameters().to_vec(),
            random_parameters: random_parameters
                .get(&(declaring.clone(), name.clone()))
                .cloned()
                .unwrap_or_default(),
        });
    }
    let enum_name = match &alias {
        Some(alias) => format!("{alias}::Op"),
        None => "Op".to_owned(),
    };
    let operation_enum = operation_enum(&enum_name, synthesis, cases, source, package_name)
        .ok_or_else(|| unsupported(location))?;

    let mut receiver_cases = Vec::new();
    for operation in &operations {
        if !receiver_cases
            .iter()
            .any(|(ty, _)| ty == &operation.declaring)
        {
            receiver_cases.push((
                operation.declaring.clone(),
                format!("Receiver{}", receiver_cases.len()),
            ));
        }
    }
    let receiver_union = (!receiver_cases.is_empty())
        .then(|| key(&[synthesis, "receiver"]).ok_or_else(|| unsupported(location)))
        .transpose()?;
    let receiver_type = if let Some(handle) = &receiver_union {
        let members = receiver_cases
            .iter()
            .map(|(ty, case)| {
                Ok(UnionMemberDeclaration::resolved(
                    Identifier::new(case.clone()).map_err(|_| unsupported(location))?,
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

    let argument_fields = argument_fields(&operations);
    let arguments = key(&[synthesis, "arguments"]).ok_or_else(|| unsupported(location))?;
    composites.push(CompositeDeclaration::new(
        arguments.clone(),
        "arguments",
        CompositeShape::Record(
            argument_fields
                .clone()
                .into_iter()
                .map(|(name, value_type)| {
                    FieldDeclaration::new(name, value_type, Presence::Optional)
                })
                .collect(),
        ),
    ));
    let step = key(&[synthesis, "step"]).ok_or_else(|| unsupported(location))?;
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
            FieldDeclaration::new("receiver", receiver.clone(), Presence::Required),
        );
    }
    if let Some(time_source) = time_source {
        step_fields.push(FieldDeclaration::new(
            "delay",
            ValueType::Quantity(filament_exact::UnitId::declared(
                time_source.unit_node.clone(),
            )),
            Presence::Required,
        ));
    }
    composites.push(CompositeDeclaration::new(
        step.clone(),
        "step",
        CompositeShape::Record(step_fields),
    ));
    let plan = key(&[synthesis, "plan"]).ok_or_else(|| unsupported(location))?;
    let probability =
        key(&[synthesis, "plan", "probability"]).ok_or_else(|| unsupported(location))?;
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
            ValueType::collection(CollectionType::new(
                CollectionKind::Sequence,
                ValueType::Composite(step.clone()),
                None,
            )),
            Presence::Required,
        ),
    ];
    if let Some(time_source) = time_source {
        plan_fields.push(FieldDeclaration::new(
            "elapsed",
            ValueType::Quantity(filament_exact::UnitId::declared(
                time_source.unit_node.clone(),
            )),
            Presence::Required,
        ));
    }
    let probability_type = ValueType::Rational(
        filament_exact::RationalDomain::new(
            filament_exact::IntegerInterval::new(
                filament_exact::Integer::zero(),
                filament_exact::Integer::one(),
            )
            .map_err(|_| unsupported(location))?,
            filament_exact::IntegerInterval::new(
                filament_exact::Integer::one(),
                filament_exact::Integer::from(u64::MAX),
            )
            .map_err(|_| unsupported(location))?,
        )
        .map_err(|_| unsupported(location))?,
    );
    plan_fields.push(FieldDeclaration::new(
        "probability",
        probability_type,
        Presence::Required,
    ));
    composites.push(CompositeDeclaration::new(
        plan.clone(),
        "plan",
        CompositeShape::Record(plan_fields),
    ));

    let scope = scope
        .with_plan_types(composites, operation_enum.clone())
        .ok_or_else(|| unsupported(location))?;
    Ok(CheckedPlan {
        shape: PlanShape {
            plan,
            probability,
            state,
            step,
            arguments,
            receiver_type,
            receiver_union,
            receiver_cases,
            grammar: grammar.clone(),
            hybrid: false,
            inline,
            objects,
            populations,
            operations,
            operation_enum,
            time_source: time_source.cloned(),
            argument_fields,
        },
        scope,
    })
}

/// Inputs from synthesis checking used to declare one checked plan value.
pub(crate) struct PlanValueContext<'a> {
    pub(crate) named: &'a NamedScope,
    pub(crate) form: &'a fsl_forms::SynthesisForm,
    pub(crate) grammar: &'a EffectiveId,
    pub(crate) random_parameters: &'a BTreeMap<(EffectiveId, String), Vec<usize>>,
    pub(crate) time_source: Option<&'a super::temporal_clause::ModelTimeSource>,
    pub(crate) source: &'a fsl_foundation::source::provenance::RawSourceRef,
    pub(crate) package_name: &'a str,
    pub(crate) location: &'a Location,
}

/// Declare the generated plan record for a hybrid grammar (FSpec FR-819).
/// Hybrid plans carry a mode at each boundary and an exact dwell at each
/// transition; they do not have the object populations or operation records
/// of a state-model plan.
#[implements("FR-1021-AC-3")]
pub(crate) fn declare_hybrid(
    scope: &Scope,
    form: &fsl_forms::SynthesisForm,
    hybrid: &fsl_forms::HybridForm,
    source: &fsl_foundation::source::provenance::RawSourceRef,
    package_name: &str,
    location: &Location,
) -> Result<CheckedPlan, SemanticCheckRefusal> {
    let synthesis = form.name.name.as_str();
    let mut cases = hybrid
        .modes
        .iter()
        .map(|mode| mode.name.name.clone())
        .collect::<Vec<_>>();
    cases.sort();
    cases.dedup();
    let mode_name = format!("{}::Mode", hybrid.name.name);
    let mode_enum = operation_enum(&mode_name, synthesis, cases, source, package_name)
        .ok_or_else(|| unsupported(location))?;

    let state = key(&[synthesis, "hybrid", "state"]).ok_or_else(|| unsupported(location))?;
    let step = key(&[synthesis, "hybrid", "step"]).ok_or_else(|| unsupported(location))?;
    let plan = key(&[synthesis, "hybrid", "plan"]).ok_or_else(|| unsupported(location))?;
    let probability =
        key(&[synthesis, "hybrid", "plan", "probability"]).ok_or_else(|| unsupported(location))?;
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
                        RationalDomain::new(
                            IntegerInterval::new(Integer::from(0_i64), Integer::from(i64::MAX))
                                .map_err(|_| unsupported(location))?,
                            IntegerInterval::new(Integer::from(1_i64), Integer::from(i64::MAX))
                                .map_err(|_| unsupported(location))?,
                        )
                        .map_err(|_| unsupported(location))?,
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
                    ValueType::collection(CollectionType::new(
                        CollectionKind::Sequence,
                        ValueType::Composite(step.clone()),
                        None,
                    )),
                    Presence::Required,
                ),
                FieldDeclaration::new(
                    "probability",
                    ValueType::Rational(
                        RationalDomain::new(
                            IntegerInterval::new(Integer::zero(), Integer::one())
                                .ok_or_else(|| unsupported(location))?,
                            IntegerInterval::new(Integer::one(), Integer::from(u64::MAX))
                                .ok_or_else(|| unsupported(location))?,
                        )
                        .ok_or_else(|| unsupported(location))?,
                    ),
                    Presence::Required,
                ),
            ]),
        ),
    ];
    let scope = scope
        .with_plan_types(composites, mode_enum.clone())
        .ok_or_else(|| unsupported(location))?;
    Ok(CheckedPlan {
        shape: PlanShape {
            plan,
            probability,
            state,
            step,
            arguments: key(&[synthesis, "hybrid", "arguments"])
                .ok_or_else(|| unsupported(location))?,
            receiver_type: None,
            receiver_union: None,
            receiver_cases: Vec::new(),
            grammar: EffectiveId::new(
                None,
                OriginalDeclarationKey::new(
                    "filament.plan-value",
                    format!("{synthesis}::hybrid::grammar"),
                ),
            ),
            hybrid: true,
            inline: Vec::new(),
            objects: BTreeMap::new(),
            populations: Vec::new(),
            operations: Vec::new(),
            operation_enum: mode_enum,
            time_source: None,
            argument_fields: Vec::new(),
        },
        scope,
    })
}

/// The unordered enum `name` over `cases`, admitted under the authored
/// source owner and qualified by the synthesis declaration.
fn operation_enum(
    name: &str,
    synthesis: &str,
    mut cases: Vec<String>,
    source: &fsl_foundation::source::provenance::RawSourceRef,
    package_name: &str,
) -> Option<EnumBinding> {
    // FR141: unordered nominal enum members are case-sorted. Invocation
    // order remains the separate PlanShape.operations declaration order.
    cases.sort();
    let subject = OwnerSubject::new(source.authority(), source.identity(), package_name);
    let owners = OwnerSelection::new([NodeOwner::Source(subject.clone())]);
    let preimage = EnumDeclarationPreimage::new(
        NodeOwner::Source(subject),
        std::iter::once(synthesis)
            .chain(name.split("::"))
            .map(str::to_owned)
            .collect(),
        false,
        cases.clone(),
    )
    .ok()?;
    let key = preimage.key().ok()?;
    let declaration = AdmittedEnumDeclaration::admit(preimage, key.clone(), &owners).ok()?;
    let mut members = Vec::with_capacity(cases.len());
    for case in cases {
        let member = EnumMemberPreimage::new(key.clone(), case).ok()?;
        let member_key = member.key().ok()?;
        members.push(declaration.admit_member(&member, member_key).ok()?);
    }
    Some(EnumBinding {
        name: name.to_owned(),
        declaration,
        members,
    })
}

#[cfg(test)]
mod key_tests {
    use filament_exact::{NodeKey, PathSegment};

    use super::{key, PLAN_PACKAGE};

    /// A plan node keys as its text segments under the plan package, ordinal
    /// 0; the producer's own output is compared with a hand-written key.
    #[test]
    fn a_plan_key_is_its_text_segments() {
        let expected = NodeKey::new(
            PLAN_PACKAGE,
            vec![
                PathSegment::Text("a".to_owned()),
                PathSegment::Text("b".to_owned()),
            ],
            0,
        )
        .unwrap();
        assert_eq!(key(&["a", "b"]), Some(expected));
    }
}
