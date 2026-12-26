// SPDX-License-Identifier: AGPL-3.0-or-later
//! The message text of the front-end refusals, and the source spelling of the
//! value types they name.

use filament_checked::model::protocol::AccessClass;
use filament_semantic_value::location::ExpressionLocation as Location;
use fsl_cst::CompleteDiagnostic;
use fsl_forms::{ClauseTextRefusal, FormsCause, FormsRefusal};
use fsl_foundation::source::provenance::SourceRegion;
use fsl_semantics::check::{
    AssemblyCause, CheckCause, ClockSelectionFault, ExtensionCause, Obligation, ProbabilisticCause,
    ProtocolAnchorCause, ProvedInterval, RefinementCause, RowClass, SemanticCheckRefusal,
    ShadowedDeclaration, SourceObjectFault, TemporalCause, TimeTypeMismatchReason, TimeUnitCause,
    TopologyRetained,
};
use fsl_semantics::model::intake::{UnitIntakeCause, UnitIntakeRefusal};
use ix_trace_rs::implements;

use super::LocatedAssemblyRefusal;

/// A readable account of a kept operation clause's parse failure.
pub(super) fn clause_text_message(failure: &ClauseTextRefusal) -> String {
    match failure {
        ClauseTextRefusal::Source(diagnostic) => diagnostic.message.clone(),
        ClauseTextRefusal::Forms(refusal) => forms_message(refusal),
        ClauseTextRefusal::NotOneExpression => "the text is not one expression".to_owned(),
    }
}

/// A readable account of an S2 failure.
fn forms_message(refusal: &FormsRefusal) -> String {
    match &refusal.cause {
        FormsCause::RecoveringCst => {
            "the source has a syntax error the parser recovered from".to_owned()
        }
        FormsCause::DiagnosedSource(code) => {
            format!("the source carries a {} diagnostic", code.as_str())
        }
        FormsCause::NoDispatchEntry {
            construct,
            text,
            declaration,
            ..
        }
        | FormsCause::UnrepresentedConstruct {
            construct,
            text,
            declaration,
            ..
        } => {
            let message = match construct {
                fsl_forms::ConstructKind::Declaration => {
                    format!("`{text}` declarations are not supported yet")
                }
            };
            if let Some(declaration) = declaration {
                format!("{message} (declaration {declaration})")
            } else {
                message
            }
        }
        FormsCause::UnexpectedShape { .. } => {
            "a node does not have the shape of its grammar rule".to_owned()
        }
    }
}

/// FR-763 messages lead with the source construct so the first words of the
/// diagnostic identify what the author needs to change.
pub(super) fn forms_refusal_message(refusal: &FormsRefusal) -> String {
    forms_message(refusal)
}

/// A readable account of an I1 refusal.
pub(crate) fn intake_message(cause: &UnitIntakeCause) -> String {
    match cause {
        UnitIntakeCause::Refused(refusals) => refusals
            .iter()
            .map(|entry| {
                format!(
                    "{} ({}): {}",
                    entry.code.as_str(),
                    entry.cause.as_str(),
                    entry.detail
                )
            })
            .collect::<Vec<_>>()
            .join("\n"),
        UnitIntakeCause::Invariant => "the record reader refused with no refusal".to_owned(),
        UnitIntakeCause::Limit(incomplete) => format!(
            "model normalization reached its `{}` limit ({})",
            incomplete.cause.as_str(),
            incomplete.bound.unwrap_or_default()
        ),
        // A stop of the caller's bounds is the stop it is, not a finding.
        UnitIntakeCause::Stopped(_) => "unit intake stopped".to_owned(),
    }
}

pub(super) fn intake_entry_message(
    alias: &str,
    entry: &fsl_semantics::model::normalize::ModelRefusal,
) -> String {
    format!(
        "domain package intake refused `model {alias}`: {} ({}): {}",
        entry.code.as_str(),
        entry.cause.as_str(),
        entry.detail
    )
}

pub(super) fn intake_refusal_message(refusal: &UnitIntakeRefusal) -> String {
    match &refusal.cause {
        UnitIntakeCause::Refused(entries) => entries
            .iter()
            .map(|entry| intake_entry_message(&refusal.alias, entry))
            .collect::<Vec<_>>()
            .join("\n"),
        cause => format!(
            "domain package intake refused `model {}`: {}",
            refusal.alias,
            intake_message(cause)
        ),
    }
}

/// A readable account of every assembler error in assembly order.
pub(super) fn assembly_message(refusal: &LocatedAssemblyRefusal) -> String {
    refusal
        .iter()
        .map(|pair| assembly_error_message(&pair.first().cause))
        .collect::<Vec<_>>()
        .join("\n")
}

pub(super) fn assembly_error_message(cause: &AssemblyCause) -> String {
    match cause {
        AssemblyCause::Profile(refusal) => refusal.message(),
        AssemblyCause::EmptyUnitList => "the package has no source units".to_owned(),
        AssemblyCause::UnresolvedTypeName { name } => format!("no declaration is named `{name}`"),
        AssemblyCause::UnresolvedUnitName { name, packages } => {
            if packages.is_empty() {
                format!("no unit is named `{name}`")
            } else {
                let spellings = packages
                    .iter()
                    .map(|package| format!("`{package}`"))
                    .collect::<Vec<_>>()
                    .join(", ");
                format!(
                    "no unit of this unit is named `{name}`; the selected packages {spellings} each declare one, reached as `Alias::{name}`"
                )
            }
        }
        AssemblyCause::ImportedTypeName { name } => {
            format!("`{name}` names an imported declaration, which stands only as a callee")
        }
        AssemblyCause::AmbiguousTypeName { name, .. } => {
            format!("`{name}` names more than one candidate")
        }
        AssemblyCause::IllFormedBounds(_) => "a type's declared bounds are ill-formed".to_owned(),
        AssemblyCause::AliasCycle { edges } => format!(
            "the alias `{}` reaches itself",
            edges.first().map_or("", |(alias, _)| alias.as_str())
        ),
        AssemblyCause::UndeclaredAlias { alias } => {
            format!("`using {alias}` names no profile selection")
        }
        AssemblyCause::DuplicateAlias { alias, .. } => {
            format!("the selection alias `{alias}` is declared more than once")
        }
        AssemblyCause::InvalidTypeDeclaration(_) => {
            "the records and tuples are not an admitted declaration set".to_owned()
        }
        AssemblyCause::Stopped(_) => "the type registry stopped".to_owned(),
        AssemblyCause::TypeLimit(limit) => format!(
            "{} (bound {}, reached {})",
            limit.kind().catalog_cause(),
            limit.configured_bound(),
            limit.actual()
        ),
        AssemblyCause::Handle(_) => "a declared type's handle could not be encoded".to_owned(),
        AssemblyCause::DuplicateEnumMember {
            enumeration, case, ..
        } => format!("the enum `{enumeration}` declares the case `{case}` more than once"),
        AssemblyCause::DuplicateQuantityName { name, .. } => {
            format!("the dimension or unit `{name}` is declared more than once")
        }
        AssemblyCause::UnresolvedQuantityName { name } => {
            format!("no dimension or unit is named `{name}`")
        }
        AssemblyCause::UnresolvedDimensionTerm { dimension, term } => {
            format!("dimension `{dimension}` names undeclared term `{term}`")
        }
        AssemblyCause::UnanchoredBaseDimension { dimension, unit } => {
            format!("the base dimension `{dimension}` of unit `{unit}` has no unit")
        }
        AssemblyCause::UnresolvedModelQuantityType {
            name,
            member_identity,
            member_path,
        } => format!(
            "model member `{member_identity}` has {member_path} naming undeclared unit `{name}`"
        ),
        AssemblyCause::QuantityCycle { .. } => "a dimension or unit reaches itself".to_owned(),
        AssemblyCause::ZeroDenominator => "an exact number has a zero denominator".to_owned(),
        AssemblyCause::DecimalScaleLimit(limit) => format!(
            "a decimal scale is above the bound {} (reached {}); raise `{}`",
            limit.configured_bound(),
            limit.actual(),
            limit.setting()
        ),
        AssemblyCause::DimensionEquivalence { retained, .. } => {
            format!(
                "the dimension equivalence is not admissible at {}",
                retained
                    .iter()
                    .map(spelled_retained)
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        }
        AssemblyCause::UnitGraphTopology { retained, .. } => {
            format!(
                "the unit graph is not admissible at {}",
                retained
                    .iter()
                    .map(|value| match value {
                        TopologyRetained::Unit { name, .. }
                        | TopologyRetained::Dimension { name, .. }
                        | TopologyRetained::TargetName(name) => name.clone(),
                        TopologyRetained::Scale(value) => spelled_rational(value),
                        TopologyRetained::Offset(value) => spelled_rational(value),
                        TopologyRetained::Edge { from, to } => format!("{from} -> {to}"),
                    })
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        }
        AssemblyCause::NominalAdmission(_) => {
            "an enum declaration could not be admitted".to_owned()
        }
        AssemblyCause::DimensionClassProjection(refusal) => {
            format!("admitted dimension classes could not be projected: {refusal}")
        }
        AssemblyCause::UnsuppliedImport { identity } => {
            format!("`import \"{identity}\"` names a library no dependency input supplies")
        }
        AssemblyCause::UnadmittedModel { alias } => {
            format!("`model {alias}` names no admitted domain package")
        }
        AssemblyCause::UnsupportedModelMember { alias, node } => format!(
            "the domain package of `model {alias}` declares `{node}`, which no type environment \
             entry represents yet"
        ),
        AssemblyCause::SourceObject(fault) => match fault {
            SourceObjectFault::NotAnObjectType { name } => {
                format!("`{name}` is not a source object type")
            }
            SourceObjectFault::NotAReference { name } => {
                format!("`{name}` is not a reference the operation can delete")
            }
            SourceObjectFault::MissingMember { name } => {
                format!("no field or operation `{name}` is declared or inherited here")
            }
            SourceObjectFault::SupertypeCycle { edges } => format!(
                "the object type `{}` is its own supertype",
                edges.first().map_or("", |(subtype, _)| subtype.as_str())
            ),
            SourceObjectFault::ModelAliasAsType { alias } => format!(
                "`{alias}` is a model alias; a context names `{alias}::Type` or a source type"
            ),
            SourceObjectFault::Normalization(refusal) => refusal.detail.clone(),
            SourceObjectFault::Limit(_) => {
                "normalizing the source object types reached a limit".to_owned()
            }
            SourceObjectFault::UnsupportedType => {
                "a source object member's type is not supported yet".to_owned()
            }
        },
        AssemblyCause::ModelType { alias, node } => {
            format!("the domain package of `model {alias}` has no effective type for `{node}`")
        }
        AssemblyCause::UnresolvedOperation { context, operation } => {
            format!("`{context}` has no operation `{operation}`")
        }
        AssemblyCause::UnresolvedTerminalModel { alias } => {
            format!("`terminal ... on {alias}` names no `model` declaration of the unit")
        }
        AssemblyCause::UnresolvedTerminalState { model } => {
            format!("`terminal when` on `{model}`: the model declares no population to range over")
        }
        AssemblyCause::AmbiguousTerminalState { model } => format!(
            "`terminal when` on `{model}`: the model's populations range over more than one \
             object type"
        ),
        AssemblyCause::AmbiguousTerminal { model, spans } => {
            format!("{} `terminal` declarations are on `{model}`", spans.len())
        }
        AssemblyCause::AmbiguousOperation { context, operation } => {
            format!("`{context}` inherits more than one operation `{operation}`")
        }
        AssemblyCause::DuplicateOperationBody { operation, bodies } => format!(
            "{} operation-body declarations resolve to the operation `{}`",
            bodies.len(),
            operation.node
        ),
        AssemblyCause::OverNotObjectType { claim } => {
            format!("the `over` type of state-graph claim `{claim}` is not an object type")
        }
        AssemblyCause::DuplicateStateGraphClaim { name, .. } => {
            format!("a second state-graph claim is named `{name}`")
        }
        AssemblyCause::UnresolvedPopulationBound { name } => {
            format!("`bound` names `{name}`, which no declaration resolves")
        }
        AssemblyCause::AmbiguousPopulationBound { name, spans } => {
            format!("{} `bound` declarations share `{name}`", spans.len())
        }
        AssemblyCause::AmbiguousPopulation {
            context,
            populations,
        } => format!(
            "`{context}` is a member type of more than one population: {}",
            populations
                .iter()
                .map(|population| population.node.as_str())
                .collect::<Vec<_>>()
                .join(", ")
        ),
        AssemblyCause::UnsupportedLayerForm { layer, form } => format!(
            "{} is not an admitted form of `{}`",
            form.refusal_cause(),
            layer.identity()
        ),
        AssemblyCause::UnselectedModelConstruct(gate) => format!(
            "{} needs the header profile `{}`",
            detail::model_family_phrase(gate.family),
            gate.required_layer().identity()
        ),
        AssemblyCause::TimedNotChecked(construct) => {
            format!("{} builds but is not checked yet", construct.description())
        }
    }
}

/// Render a proved interval for a checker diagnostic.
fn interval_source(interval: &ProvedInterval) -> String {
    let lower = interval
        .lower
        .as_ref()
        .map_or_else(|| "-inf".to_owned(), |bound| spelled_integer(bound));
    let upper = interval
        .upper
        .as_ref()
        .map_or_else(|| "+inf".to_owned(), |bound| spelled_integer(bound));
    format!("[{lower}, {upper}]")
}

/// A readable account of every checker refusal, in check order.
pub(super) fn check_message<'a>(
    refusals: impl IntoIterator<Item = &'a SemanticCheckRefusal>,
) -> String {
    let messages: Vec<_> = refusals.into_iter().map(check_message_one).collect();
    if messages.is_empty() {
        return "no refusal recorded".to_owned();
    }
    messages.join("\n")
}

#[implements("FSpec-FR-151-AC-9", "FSpec-FR-047-AC-4")]
pub(super) fn checked_imported_origin(
    refusal: &SemanticCheckRefusal,
) -> Option<Option<(&str, &str, fsl_foundation::SourceCoordinates)>> {
    use fsl_semantics::model::refusal::ModelRefusalCause;

    match &*refusal.cause {
        CheckCause::PlanUnboundedParameter { origin, .. } => Some(
            origin
                .as_ref()
                .map(|origin| (origin.path.as_str(), origin.artifact.as_str(), origin.span)),
        ),
        CheckCause::ModelConformance(failure)
            if matches!(
                failure.cause,
                ModelRefusalCause::SubsettingType { .. }
                    | ModelRefusalCause::VarianceResult
                    | ModelRefusalCause::MultiplicityNarrowing { .. }
                    | ModelRefusalCause::TypeMismatch
                    | ModelRefusalCause::VarianceParameter { .. }
                    | ModelRefusalCause::EffectEscape { .. }
            ) =>
        {
            Some(
                failure
                    .member_origin
                    .as_ref()
                    .and_then(fsl_semantics::check::imported_source_location),
            )
        }
        _ => None,
    }
}

#[implements("FSpec-FR-151-AC-9", "FSpec-FR-047-AC-4")]
pub(super) fn checked_diagnostic(
    refusal: &SemanticCheckRefusal,
    region: Option<&SourceRegion>,
) -> crate::outcome::OutcomeDiagnostic {
    use crate::outcome::{OutcomeDiagnostic, OutcomeLocus};
    let locus = match checked_imported_origin(refusal) {
        Some(origin) => origin.map(|(path, identity, span)| OutcomeLocus::ImportedLocated {
            file: path.to_owned(),
            source_identity: identity.to_owned(),
            span,
        }),
        None => region.map(OutcomeLocus::of_region),
    };
    OutcomeDiagnostic::new(
        refusal.cause.cause(),
        refusal.cause.code().as_str(),
        locus,
        check_message_one(refusal),
    )
}

/// The one-line message of a check refusal: the code and cause head, then
/// each stage adds the detail of the cause kinds it owns. The stages own
/// disjoint cause kinds, so a stage leaves the message untouched for the rest.
fn check_message_one(first: &SemanticCheckRefusal) -> String {
    let cause = match first.type_invariant_cause() {
        Some(
            missing @ (CheckCause::MissingName(_)
            | CheckCause::MissingQualifiedName(_)
            | CheckCause::UnaliasedDomainCase { .. }),
        ) => missing,
        _ => first.cause.as_ref(),
    };
    let message = check_message_head(first);
    let message = check_message_general(message, cause);
    let message = check_message_protocol_anchor(message, cause);
    let message = check_message_checks(message, cause, &first.location);
    let message = check_message_probabilistic(message, cause);
    check_message_temporal(message, cause)
}

/// Stage 1: the code, the cause and the type-invariant locus.
fn check_message_head(first: &SemanticCheckRefusal) -> String {
    let mut message = first.cause.code().as_str().to_owned();
    if let Some(cause) = first.cause.cause() {
        message = format!("{message} ({cause})");
    }
    if let CheckCause::TypeInvariant(refusal) = &*first.cause {
        message = format!(
            "{message}: the invariant `{}` at {}",
            refusal.clause.node,
            refusal.member()
        );
    }
    message
}

/// Stage 2: names, fields, layers, clocks and plan causes.
fn check_message_general(message: String, cause: &CheckCause) -> String {
    let mut message = message;
    match cause {
        CheckCause::NullExpression => {
            message = format!(
                "{message}: `null` is only a record field's explicit-null state; \
                 use `none` or `absent` for an empty option"
            );
        }
        CheckCause::EmptyPackage {
            package_name,
            sources,
        } => {
            let identities = sources
                .iter()
                .map(|source| format!("{}:{}", source.authority(), source.identity()))
                .collect::<Vec<_>>()
                .join(", ");
            message = format!(
                "{message}: checked package `{package_name}` needs at least one declaration that has a node; a type alias has none (sources: {identities})"
            );
        }
        CheckCause::OperandTypeMismatch {
            operator,
            left_type,
            right_type,
        } => {
            let operator = match operator {
                fsl_forms::BinaryOperator::Add => "+",
                fsl_forms::BinaryOperator::Subtract => "-",
                fsl_forms::BinaryOperator::Multiply => "*",
                fsl_forms::BinaryOperator::Divide => "/",
                fsl_forms::BinaryOperator::IntegerDiv => "div",
                fsl_forms::BinaryOperator::IntegerRem => "rem",
                fsl_forms::BinaryOperator::IntegerMod => "mod",
                fsl_forms::BinaryOperator::Equal => "=",
                fsl_forms::BinaryOperator::NotEqual => "!=",
                fsl_forms::BinaryOperator::Less => "<",
                fsl_forms::BinaryOperator::LessOrEqual => "<=",
                fsl_forms::BinaryOperator::Greater => ">",
                fsl_forms::BinaryOperator::GreaterOrEqual => ">=",
                fsl_forms::BinaryOperator::And => "and",
                fsl_forms::BinaryOperator::Or => "or",
                fsl_forms::BinaryOperator::Implies => "implies",
            };
            message = format!(
                "{message}: operator `{operator}` has operands of types `{}` and `{}`",
                value_type_source(left_type),
                value_type_source(right_type)
            );
        }
        CheckCause::StateGraph(cause) => {
            if let fsl_semantics::check::StateGraphCause::NotStateLayer {
                alias, identity, ..
            } = &**cause
            {
                message = format!(
                    "{message}: `using {alias}` selects `{identity}`, which is not a state-bearing \
                     layer; a state-graph claim checks under a state-bearing layer profile"
                );
            }
            if let fsl_semantics::check::StateGraphCause::Predicate { cause, .. } = &**cause {
                if let CheckCause::LayerEquality {
                    selected, required, ..
                } = &**cause
                {
                    message = format!(
                        "{message}: equality under `{}` requires `{}`",
                        selected.identity(),
                        required.identity()
                    );
                }
            }
        }
        CheckCause::LayerEquality {
            selected, required, ..
        } => {
            message = format!(
                "{message}: equality under `{}` requires `{}`",
                selected.identity(),
                required.identity()
            );
        }
        CheckCause::MissingName(name)
        | CheckCause::AmbiguousName { name, .. }
        | CheckCause::ClockReadingCall(name) => {
            message = format!("{message}: `{name}`");
        }
        CheckCause::MissingQualifiedName(name) => {
            message = format!("{message}: `{}`", name.name);
        }
        CheckCause::UnaliasedDomainCase {
            qualifier,
            variant,
            case,
            namespace,
        } => {
            message = match namespace {
                Some(namespace) => format!(
                    "{message}: `{qualifier}`: a domain clause writes this case \
                     `{namespace}::{variant}::{case}`"
                ),
                None => format!(
                    "{message}: `{qualifier}`: a domain clause writes this case \
                     `N::{variant}::{case}`, where `N` is a namespace whose `members` \
                     list the clause's type, and no namespace lists it"
                ),
            };
        }
        CheckCause::MissingSegment { name, offset, .. } => {
            message = format!(
                "{message}: `{name}`: `{}` names no population that can be read here",
                name.get(*offset..).unwrap_or(name)
            );
        }
        CheckCause::UnresolvedUnitName { name, packages } => {
            message = if packages.is_empty() {
                format!("{message}: `{name}` names no unit")
            } else {
                format!(
                    "{message}: `{name}` names no unit declared here (declared by {})",
                    packages.join(", ")
                )
            };
        }
        CheckCause::MissingSelf => {
            message = format!("{message}: `self` is not bound here");
        }
        CheckCause::PlanUnsupported { form, .. } => {
            message = format!("{message}: {form}");
        }
        CheckCause::PlanUnboundedParameter {
            operation,
            parameter,
            component,
            ..
        } => {
            message =
                format!("{message}: operation {operation} parameter {parameter}: {component}");
        }
        CheckCause::DuplicateClockDeclaration(collision) => {
            message = format!("{message}: {collision}");
        }
        CheckCause::AmbiguousClockDeclaration(ambiguity) => {
            message = format!("{message}: {ambiguity}");
        }
        CheckCause::PlanUnknownField { owner, field, .. }
        | CheckCause::UnknownField { owner, field, .. } => {
            message = format!("{message}: `{owner}` has no field `{field}`");
        }
        CheckCause::UndeclaredVariantCase { owner, case } => {
            message = format!("{message}: `{owner}` has no case `{case}`");
        }
        CheckCause::StateModel(refusal) => {
            if let CheckCause::UnknownField { owner, field, .. } = &refusal.cause {
                message = format!("{message}: `{owner}` has no field `{field}`");
            }
        }
        CheckCause::Hyper(cause)
            if matches!(
                cause.as_ref(),
                fsl_semantics::check::HyperCause::OutsideHyperClause
            ) =>
        {
            message = format!(
                "{message}: indexed reads using `@` are admitted only inside a `hyper` clause"
            );
        }
        // FR-104-AC-2: name the clause kind and, when the clause names one,
        // the operation `result` was written under.
        CheckCause::UnanchoredResult { clause, operation } => {
            let clause = match clause {
                Some(filament_semantic_value::temporal::StateClauseKind::Invariant) => {
                    "an invariant"
                }
                Some(filament_semantic_value::temporal::StateClauseKind::Constraint) => {
                    "a constraint"
                }
                Some(filament_semantic_value::temporal::StateClauseKind::Precondition) => {
                    "a precondition"
                }
                Some(filament_semantic_value::temporal::StateClauseKind::Postcondition) => {
                    "a postcondition of an operation with no result"
                }
                None => "no state clause",
            };
            message = match operation {
                Some(operation) => format!("{message}: {clause} of `{operation}`"),
                None => format!("{message}: {clause}"),
            };
        }
        _ => {}
    }
    message
}

/// Stage 3: FR-113: name the anchor's failing segment or ambiguous/mismatched
/// name so a protocol refusal reads like a state clause's.
fn check_message_protocol_anchor(message: String, cause: &CheckCause) -> String {
    let CheckCause::ProtocolAnchor(cause) = cause else {
        return message;
    };
    match cause.as_ref() {
                ProtocolAnchorCause::ObserveOnlyAction {
                    action, boundary, ..
                } => format!(
                    "{message}: `{action}` changes state behind observe-only boundary `{boundary}`"
                ),
                ProtocolAnchorCause::Missing { segment, .. } => {
                    format!("{message}: `{segment}`")
                }
                ProtocolAnchorCause::Ambiguous { name, .. } => {
                    format!("{message}: `{name}`")
                }
                ProtocolAnchorCause::WrongKind {
                    site,
                    actual,
                    admitted,
                    ..
                } => format!(
                    "{message}: `{site}` names a `{actual}`, not {}",
                    admitted.join(" or ")
                ),
                ProtocolAnchorCause::JoinFunctionMissing {
                    parallel, function, ..
                } => format!(
                    "{message}: parallel `{parallel}` joins on predicate `{function}`, but no function declaration resolves"
                ),
                ProtocolAnchorCause::RefusedDependency {
                    function,
                    refused_dependency,
                    ..
                } => format!(
                    "{message}: predicate `{function}` depends on refused protocol `{}` ({}/{})",
                    refused_dependency.declaration,
                    refused_dependency.code.as_str(),
                    refused_dependency.cause
                ),
                ProtocolAnchorCause::JoinFunctionKind {
                    parallel,
                    function,
                    kind,
                    ..
                } => format!(
                    "{message}: parallel `{parallel}` joins on predicate `{function}`, which resolves to a `{kind}`, not a function"
                ),
                ProtocolAnchorCause::JoinFunctionType {
                    parallel,
                    function,
                    expected_parameters,
                    actual_parameters,
                    expected_result,
                    actual_result,
                    ..
                } => format!(
                    "{message}: parallel `{parallel}` joins on predicate `{function}` with signature {} -> {}; expected {} -> {}",
                    signature_source(actual_parameters),
                    value_type_source(actual_result),
                    signature_source(expected_parameters),
                    value_type_source(expected_result),
                ),
                ProtocolAnchorCause::ChannelMismatch {
                    receive_channel,
                    send_channel,
                    ..
                } => format!(
                    "{message}: `receive` via `{receive_channel}` names a `send` via \
                     `{send_channel}`"
                ),
                ProtocolAnchorCause::Shadow { name, shadowed, .. } => {
                    let shadowed = match shadowed {
                        ShadowedDeclaration::ProfileAlias => "the unit's own profile alias",
                        ShadowedDeclaration::ModelAlias => "the unit's own model alias",
                        ShadowedDeclaration::Function => {
                            "a native function or predicate declaration"
                        }
                        ShadowedDeclaration::Type => "a native type declaration",
                        ShadowedDeclaration::Quantity => "a native dimension or unit declaration",
                        ShadowedDeclaration::Binder(_) => "another binder",
                    };
                    format!("{message}: `{name}` shadows {shadowed}")
                }
                ProtocolAnchorCause::MissingContract { entry, .. } => {
                    format!("{message}: `{entry}` names no state clause of the unit")
                }
                ProtocolAnchorCause::WrongContractAnchor {
                    entry,
                    attempt_anchor,
                    clause_anchor,
                    ..
                } => format!(
                    "{message}: `{entry}` names `{clause_anchor}`, not the attempt's own anchor \
                     `{attempt_anchor}`"
                ),
                ProtocolAnchorCause::Unimplemented {
                    name, construct, ..
                } => format!(
                    "{message}: `protocol {name}` holds a `{construct}`, which is not checked \
                     or emitted yet"
                ),
                ProtocolAnchorCause::MissingProfile { alias, .. } => {
                    format!("{message}: `using {alias}` names no profile selection of the unit")
                }
                ProtocolAnchorCause::WrongProfileKind {
                    alias,
                    selected,
                    required,
                    ..
                } => format!(
                    "{message}: `using {alias}` selects `{selected}`, which is not an admitted {required}"
                ),
                ProtocolAnchorCause::MissingRoleType { role, context, .. } => {
                    format!(
                        "{message}: role `{role}` is on `{context}`, which names no object type"
                    )
                }
                ProtocolAnchorCause::MissingRole { role, .. } => {
                    format!("{message}: `by {role}` names no role of the protocol")
                }
                ProtocolAnchorCause::BinderType { binder, fault, .. } => {
                    format!("{message}: binder `{binder}`'s type does not resolve: {}", detail::type_form_fault_text(fault))
                }
                ProtocolAnchorCause::AttemptBinderRead {
                    binder,
                    expected_result,
                    actual_result,
                    ..
                } => format!(
                    "{message}: a read of attempt binder `{binder}` of type {}, operation result is {}",
                    value_type_source(actual_result),
                    detail::optional_type_text(expected_result.as_deref())
                ),
                ProtocolAnchorCause::ChannelRole {
                    channel, end, name, ..
                } => format!(
                    "{message}: channel `{channel}` names `{name}` as its {} role, which the \
                     protocol does not declare"
                ,
                    detail::channel_end_word(*end)
                ),
                ProtocolAnchorCause::ChannelType { channel, fault, .. } => {
                    format!(
                        "{message}: channel `{channel}`'s carried type does not resolve: {}",
                        detail::type_form_fault_text(fault)
                    )
                }
                ProtocolAnchorCause::ChannelCarriesObject { channel, name, .. } => format!(
                    "{message}: channel `{channel}` carries the object type `{name}`, not a message \
                     type"
                ),
                ProtocolAnchorCause::RoleModel { role, context, .. } => format!(
                    "{message}: role `{role}` is on `{context}`, which is not a type a role takes"
                ),
                ProtocolAnchorCause::ConnectionAdmission {
                    connection, detail, ..
                } => format!("{message}: connection {}: {}", connection.node, detail),
                ProtocolAnchorCause::JoinList {
                    parallel, fault, ..
                } => format!("{message}: the join of `{parallel}` is unsound: {}", detail::join_fault_text(fault)),
                ProtocolAnchorCause::MemoryConflict {
                    outermost, nested, ..
                } => format!(
                    "{message}: `{nested}` declares a memory default other than its outermost \
                     `{outermost}`'s"
                ),
                ProtocolAnchorCause::WeakJoin {
                    parallel,
                    model,
                    policy,
                    ..
                } => format!(
                    "{message}: `{parallel}` declares `memory {}` and joins `{policy}`",
                    model.label()
                ),
                ProtocolAnchorCause::AccessOrdering {
                    attempt,
                    class,
                    ordering,
                    ..
                } => {
                    let kind = match class {
                        AccessClass::Load => "load",
                        AccessClass::Store => "store",
                        AccessClass::Rmw => "read-modify-write",
                        AccessClass::Local => "local",
                    };
                    match ordering {
                        Some(ordering) => format!(
                            "{message}: `{attempt}` is a {kind} access and takes no `{}` ordering",
                            ordering.label()
                        ),
                        None => format!(
                            "{message}: `{attempt}` is a {kind} access and needs an `ordering`"
                        ),
                    }
                }
                ProtocolAnchorCause::AccessShape {
                    attempt, locations, ..
                } => format!(
                    "{message}: `{attempt}` is not one memory access ({})",
                    locations.join(", ")
                ),
                ProtocolAnchorCause::NodeRole { node, name, .. } => {
                    format!("{message}: `{node}` names `{name}`, which is no role of the protocol")
                }
                ProtocolAnchorCause::MissingChannel { node, name, .. } => format!(
                    "{message}: `{node}` is written via `{name}`, which is no channel of the \
                     protocol"
                ),
                ProtocolAnchorCause::MissingChannelConnection { channel, name, .. } => format!(
                    "{message}: channel `{channel}` is written via `{name}`, which names no \
                     connection of the protocol"
                ),
                ProtocolAnchorCause::ChannelConnectionExport {
                    channel,
                    name,
                    required,
                    actual,
                    ..
                } => format!(
                    "{message}: channel `{channel}` uses `{name}`, which is a `{actual}`, not a \
                     `{required}`"
                ),
                ProtocolAnchorCause::ChannelPortRole { channel, role, .. } => format!(
                    "{message}: endpoint role `{role}` of channel `{channel}` is not bound to a Port"
                ),
                ProtocolAnchorCause::ChannelConnectionEnds {
                    channel,
                    connection,
                    expected,
                    actual,
                    ..
                } => format!(
                    "{message}: channel `{channel}` via connection `{connection}` resolves to \
                     ports {}, but the connection's directed ends are {}",
                    detail::ends_text(actual),
                    detail::ends_text(expected)
                ),
                ProtocolAnchorCause::ChannelConnectionCarries {
                    channel,
                    expected,
                    actual,
                    ..
                } => format!(
                    "{message}: channel `{channel}` carries {}, but its connection source Port \
                     requires {}",
                    value_type_source(actual),
                    value_type_source(expected)
                ),
                ProtocolAnchorCause::VariantType { repeat, .. } => format!(
                    "{message}: the variant of repeat `{repeat}` is neither an integer nor a \
                     tuple of integers"
                ),
                ProtocolAnchorCause::CarriesMismatch { channel, .. } => format!(
                    "{message}: the binder's type is not the type channel `{channel}` carries"
                ),
                ProtocolAnchorCause::ChannelDeliveryRange {
                    channel,
                    lower,
                    upper,
                    ..
                } => format!(
                    "{message}: channel `{channel}` delivers between {lower} and {upper}, \
                     the lower count above the upper"
                ),
                ProtocolAnchorCause::CausalCycle { nodes, .. } => format!(
                    "{message}: the causal edges form a cycle through {}",
                    nodes.join(", ")
                ),
                ProtocolAnchorCause::NoProgress { repeat, .. } => format!(
                    "{message}: the body of `repeat {repeat}` does not necessarily take a step"
                ),
        cause @ (ProtocolAnchorCause::KeyClause { .. }
        | ProtocolAnchorCause::KeyModelState { .. }
        | ProtocolAnchorCause::KeyEquality { .. }
        | ProtocolAnchorCause::SlotClause { .. }
        | ProtocolAnchorCause::SlotModelState { .. }
        | ProtocolAnchorCause::WrongObservation { .. }
        | ProtocolAnchorCause::Exhaustiveness { .. }
        | ProtocolAnchorCause::AwaitedForm { .. }
        | ProtocolAnchorCause::AwaitWindow { .. }
        | ProtocolAnchorCause::MissingTemporalProfile { .. }
        | ProtocolAnchorCause::RoleMax { .. }
        | ProtocolAnchorCause::RepeatMaxConflict { .. }
        | ProtocolAnchorCause::MissingRolePopulation { .. }
        | ProtocolAnchorCause::RolePopulationType { .. }
        | ProtocolAnchorCause::MissingRelationship { .. }
        | ProtocolAnchorCause::AmbiguousRelationshipExport { .. }
        | ProtocolAnchorCause::RelationshipExport { .. }
        | ProtocolAnchorCause::MissingRelated { .. }
        | ProtocolAnchorCause::RelatedConnection { .. }
        | ProtocolAnchorCause::RelatedEnd { .. }
        | ProtocolAnchorCause::MissingRequirement { .. }
        | ProtocolAnchorCause::RequirementKind { .. }
        | ProtocolAnchorCause::RequirementCycle { .. }) => check_message_protocol_obligation(message, cause),
    }
}

/// Stage 3, continued: key, slot, await, role-population, relationship and
/// requirement anchors.
#[implements("FR-056-AC-76")]
fn check_message_protocol_obligation(message: String, cause: &ProtocolAnchorCause) -> String {
    match cause {
        ProtocolAnchorCause::KeyClause { channel, cause, .. } => format!(
            "{message}: the FIFO key of channel `{channel}` does not check ({})",
            cause.cause().unwrap_or_default()
        ),
        ProtocolAnchorCause::KeyModelState { channel, .. } => {
            format!("{message}: the FIFO key of channel `{channel}` reads model state")
        }
        ProtocolAnchorCause::KeyEquality {
            channel,
            operator,
            key_text,
            key_type,
            ..
        } => format!(
            "{message}: key type {} of channel {channel} is not FIFO-key-stable \
                     (key {operator} {key_text})",
            value_type_source(key_type)
        ),
        ProtocolAnchorCause::SlotClause {
            node, slot, cause, ..
        } => format!(
            "{message}: the {} of `{node}` does not check ({})",
            detail::slot_word(*slot),
            cause.cause().unwrap_or_default()
        ),
        ProtocolAnchorCause::SlotModelState { node, slot, .. } => {
            format!(
                "{message}: the {} of `{node}` reads model state",
                detail::slot_word(*slot)
            )
        }
        ProtocolAnchorCause::WrongObservation {
            node,
            owner,
            binder,
            reason,
            ..
        } => format!(
            "{message}: `{node}` reads `{binder}`, which is no listed fact of `{owner}` \
                     ({})",
            reason.identifier()
        ),
        ProtocolAnchorCause::Exhaustiveness { choice, failed, .. } => format!(
            "{message}: the guards of `choice {choice}` are not exhaustive and exclusive \
                     ({})",
            failed
                .iter()
                .map(|fault| fault.identifier())
                .collect::<Vec<_>>()
                .join(", ")
        ),
        ProtocolAnchorCause::AwaitedForm {
            node, event, form, ..
        } => format!(
            "{message}: `await {node}` matches `{form} {event}`; an await matches a \
                     receive, an effect or an event"
        ),
        ProtocolAnchorCause::AwaitWindow { node, .. } => format!(
            "{message}: the `within` of `await {node}` is not a closed interval with \
                     lower <= upper"
        ),
        ProtocolAnchorCause::MissingTemporalProfile {
            construct, node, ..
        } => format!(
            "{message}: `{construct} {node}` reads a clock, but the unit selects no \
                     temporal profile"
        ),
        ProtocolAnchorCause::RoleMax { role, actual, .. } => format!(
            "{message}: replicated role `{role}` allows at most {actual} live instances; \
                     at least 1 is required"
        ),
        ProtocolAnchorCause::RepeatMaxConflict { repeat, .. } => format!(
            "{message}: post-test repeat `{repeat}` must allow its unconditional first iteration"
        ),
        ProtocolAnchorCause::MissingRolePopulation {
            role, population, ..
        } => format!(
            "{message}: replicated role `{role}` is drawn from `{population}`, which is \
                     no population of the package that declares its type"
        ),
        ProtocolAnchorCause::RolePopulationType {
            role, population, ..
        } => format!(
            "{message}: replicated role `{role}` is drawn from `{population}`, whose \
                     element type is not the role's type"
        ),
        ProtocolAnchorCause::MissingRelationship { name, .. } => {
            format!("{message}: `{name}` names no export of a selected model")
        }
        ProtocolAnchorCause::RelationshipExport { name, actual, .. } => {
            format!("{message}: `{name}` names a {actual}, not a relationship")
        }
        ProtocolAnchorCause::AmbiguousRelationshipExport {
            name, candidates, ..
        } => {
            let keys: Vec<_> = candidates.iter().map(|key| key.node.as_str()).collect();
            format!(
                "{message}: `{name}` names multiple model exports: {}",
                keys.join(", ")
            )
        }
        ProtocolAnchorCause::MissingRelated { node, name, .. } => format!(
            "{message}: `{node}` is related by `{name}`, which is no relationship of the \
                     protocol"
        ),
        ProtocolAnchorCause::RelatedConnection {
            name,
            message: detail,
            ..
        } => format!(
            "{message}: `{name}` names a Connection, which cannot be used in `related by`; \
                     {detail}"
        ),
        ProtocolAnchorCause::RelatedEnd {
            relationship, end, ..
        } => format!(
            "{message}: the {} end of `related by {relationship}` is not of the \
                     relationship end's type",
            end.identifier()
        ),
        ProtocolAnchorCause::MissingRequirement { name, .. } => {
            format!("{message}: `requires temporal {name}` names no declaration of the unit")
        }
        ProtocolAnchorCause::RequirementKind { name, kind, .. } => {
            format!("{message}: `requires temporal {name}` names a {kind}, not a temporal clause")
        }
        ProtocolAnchorCause::RequirementCycle {
            protocol, temporal, ..
        } => {
            format!("{message}: `requires temporal {temporal}` reaches `protocol {protocol}` again")
        }
        // The caller delegates only the variants above.
        _ => message,
    }
}

/// Stage 4: range, extension, abstraction, hybrid, refinement and timed causes.
/// `location` is where the refusal originates; an `abstraction`-family cause
/// names the declaration it is in from it.
fn check_message_checks(message: String, cause: &CheckCause, location: &Location) -> String {
    let mut message = message;
    match cause {
        CheckCause::Unproved(Obligation::Range {
            required,
            proved,
            operand,
        }) if operand.text().is_some() => {
            message = format!(
                "{message}: `{}` must lie in {} but is proved only in {}",
                operand.text().unwrap_or_default(),
                interval_source(required),
                interval_source(proved)
            );
        }
        CheckCause::Extension(cause) => {
            message = match cause.as_ref() {
                ExtensionCause::TypeMismatch {
                    clause,
                    expected,
                    actual,
                    ..
                } => format!(
                    "{message}: clause `{clause}` is checked against `{expected}` but its value is `{actual}`"
                ),
                ExtensionCause::AmbiguousName { name, .. } => {
                    format!("{message}: `{name}` names an extension form and another declaration")
                }
                ExtensionCause::Cycle { cycle, .. } => {
                    format!(
                        "{message}: the forms {} reach themselves",
                        cycle.join(" -> ")
                    )
                }
                ExtensionCause::UnheldKeyword { keyword, .. } => {
                    format!(
                        "{message}: `{keyword}` is the leading keyword of no selected extension"
                    )
                }
                ExtensionCause::ClauseOrder {
                    found, expected, ..
                } => format!(
                    "{message}: found {}, expected {}",
                    found
                        .as_deref()
                        .map_or("no clause".to_owned(), |name| format!("clause `{name}`")),
                    expected
                        .as_deref()
                        .map_or("no further clause".to_owned(), |name| format!(
                            "clause `{name}`"
                        )),
                ),
            };
        }
        CheckCause::Abstraction(refusal) => {
            message = format!(
                "{message}: in {}: {}",
                detail::abstraction_declaration_phrase(refusal, &location.origin),
                detail::abstraction_text(refusal)
            );
        }
        CheckCause::Hybrid(cause) => {
            message = format!(
                "{message}: in a hybrid model or temporal claim: {}",
                detail::hybrid_text(cause)
            );
        }
        CheckCause::TerminalWithoutObjectType { name, .. } => {
            message = format!("{message}: `terminal {name}` is on a model with no object type");
        }
        CheckCause::RefinementNotEmitted { name, .. } => {
            message = format!("{message}: `refinement {name}` checks but is not emitted yet");
        }
        CheckCause::Refinement(refusal) => {
            let detail = match &refusal.cause {
                RefinementCause::Unresolved { name, .. } => {
                    format!("the refinement refers to unresolved name `{name}`")
                }
                RefinementCause::MissingRow {
                    class: RowClass::Step,
                    name,
                } => format!("the refinement has no step row for `{name}`"),
                RefinementCause::MissingRow {
                    class: RowClass::Object,
                    name,
                } => format!("the refinement has no object row for `{name}`"),
                RefinementCause::MissingRow {
                    class: RowClass::Population,
                    name,
                } => format!("the refinement has no population row for `{name}`"),
                _ => format!("in `refinement {}`", refusal.refinement),
            };
            message = format!("{message}: {detail}");
        }
        CheckCause::TimedNotChecked { construct, .. } => {
            message = format!("{message}: {} is not checked yet", construct.description());
        }
        _ => {}
    }
    message
}

/// Stage 5: FR-185, FR-186: name what the `Probabilistic` check refused.
fn check_message_probabilistic(message: String, cause: &CheckCause) -> String {
    let CheckCause::Probabilistic(cause) = cause else {
        return message;
    };
    match cause.as_ref() {
        ProbabilisticCause::InvalidWeight { owner, .. } => {
            format!(
                "{message}: {} has a weight that is not a positive exact rational",
                detail::weight_owner_text(owner)
            )
        }
        ProbabilisticCause::ZeroDenominator { .. } => {
            format!("{message}: a rational has the denominator 0")
        }
        ProbabilisticCause::RepeatedSupportValue {
            operation,
            parameter,
            ..
        } => {
            format!("{message}: `{operation}({parameter})` lists a value twice in its distribution")
        }
        ProbabilisticCause::DuplicateDistribution {
            operation,
            parameter,
            ..
        } => format!("{message}: `{operation}({parameter})` already has a distribution"),
        ProbabilisticCause::DuplicateWeight {
            workload,
            operation,
            ..
        } => format!("{message}: workload `{workload}` weights `{operation}` twice"),
        ProbabilisticCause::DuplicateReward {
            reward, operation, ..
        } => format!("{message}: reward `{reward}` is already declared on `{operation}`"),
        ProbabilisticCause::InvalidDelay {
            operation, fault, ..
        } => format!(
            "{message}: the delay of `{operation}` is malformed: {}",
            detail::delay_fault_text(*fault)
        ),
        ProbabilisticCause::DelayOnUntimedModel { operation, .. } => {
            format!("{message}: `{operation}` has a delay, but its model is not `time dense`")
        }
        ProbabilisticCause::QuantileOverFraction { claim, .. } => {
            format!("{message}: claim `{claim}` takes a quantile of a fraction, which has none")
        }
        ProbabilisticCause::StateReadInReward {
            reward, operation, ..
        } => {
            format!("{message}: reward `{reward}` on `{operation}` reads state or an ambient value")
        }
        ProbabilisticCause::NegativeReward {
            reward,
            operation,
            arguments,
        } => format!(
            "{message}: reward `{reward}` on `{operation}` is negative for arguments {}",
            detail::arguments_text(arguments)
        ),
        ProbabilisticCause::QualitativeThreshold {
            claim,
            qualitative_form,
            ..
        } => {
            let form = match qualitative_form {
                Some(fsl_semantics::check::QualitativeForm::Possible) => {
                    "; a threshold of 0 is equivalent to a `possible` property"
                }
                Some(fsl_semantics::check::QualitativeForm::Always) => {
                    "; a threshold of 1 is equivalent to an `always` claim"
                }
                None => "",
            };
            format!(
                "{message}: the probability threshold or level of claim `{claim}` must be \
                         strictly between 0 and 1 (for example, `0.99`, not `99`){form}"
            )
        }
        ProbabilisticCause::PartialConfidence { claim, fault, .. } => format!(
            "{message}: the confidence of claim `{claim}` must state alpha, beta and \
                     indifference once each: {}",
            detail::confidence_fault_text(fault)
        ),
        ProbabilisticCause::InvalidConfidence {
            claim, parameter, ..
        } => format!("{message}: `{parameter}` of claim `{claim}` is out of range"),
        ProbabilisticCause::UnresolvedOperation { name, .. } => {
            format!("{message}: `{name}` names no operation of a selected model")
        }
        ProbabilisticCause::AmbiguousOperation { name, .. } => {
            format!("{message}: `{name}` names more than one operation")
        }
        ProbabilisticCause::UnresolvedParameter {
            operation,
            parameter,
            ..
        } => format!("{message}: `{operation}` has no parameter `{parameter}`"),
        ProbabilisticCause::UnresolvedModel {
            workload, model, ..
        } => format!("{message}: workload `{workload}` names no model `{model}`"),
        ProbabilisticCause::ValueOutsideType {
            operation,
            parameter,
            ..
        } => {
            format!("{message}: a value of `{operation}({parameter})` is not a literal of its type")
        }
        ProbabilisticCause::RandomReadInPrecondition {
            operation,
            parameter,
            precondition,
        } => format!(
            "{message}: precondition {} of `{operation}` reads its random \
                     parameter `{parameter}`",
            detail::precondition_text(precondition)
        ),
        ProbabilisticCause::IncompleteWorkload {
            workload,
            operation,
            ..
        } => format!("{message}: workload `{workload}` gives `{operation}` no weight"),
        ProbabilisticCause::UnknownOperation {
            workload,
            operation,
            ..
        } => format!(
            "{message}: workload `{workload}` weights `{operation}`, which is not in its model"
        ),
        ProbabilisticCause::RewardType {
            reward, operation, ..
        } => format!(
            "{message}: reward `{reward}` on `{operation}` is neither an integer nor a quantity"
        ),
        ProbabilisticCause::DuplicateWorkload { workload, .. } => {
            format!("{message}: a workload `{workload}` is already declared")
        }
        ProbabilisticCause::UnresolvedSubject { claim, subject, .. } => {
            format!("{message}: claim `{claim}` is over `{subject}`, which names no model")
        }
        ProbabilisticCause::TraceSubject { claim, subject, .. } => format!(
            "{message}: claim `{claim}` is over the trace subject `{subject}`; a \
                     probabilistic claim has a model subject, and observed statistics of a trace \
                     are window aggregates (FR-194)"
        ),
        ProbabilisticCause::TimeTypeMismatch {
            claim,
            reason: TimeTypeMismatchReason::MissingTimeBinding,
            ..
        } => format!(
            "{message}: claim `{claim}` has a time-valued position, but its subject's \
                     model declares no time binding"
        ),
        ProbabilisticCause::TimeTypeMismatch {
            claim,
            reason: TimeTypeMismatchReason::IncompatiblePosition,
            ..
        } => format!(
            "{message}: the time-valued position of claim `{claim}` does not match its \
                     model's time type"
        ),
        ProbabilisticCause::UnresolvedProfile { claim, alias, .. } => {
            format!("{message}: claim `{claim}` uses `{alias}`, which names no profile")
        }
        ProbabilisticCause::NotTemporalProfile { claim, profile, .. } => format!(
            "{message}: claim `{claim}` is checked under `{profile}`, which is not a \
                     temporal profile"
        ),
        ProbabilisticCause::UnboundedEvent { claim, .. } => format!(
            "{message}: the event of claim `{claim}` needs a finite window: every \
                     operator takes a closed interval under a bounded profile"
        ),
        ProbabilisticCause::UnresolvedWorkload {
            claim, workload, ..
        } => format!("{message}: claim `{claim}` is under `{workload}`, which names no workload"),
        ProbabilisticCause::ForeignWorkload {
            claim,
            workload,
            model,
            ..
        } => format!(
            "{message}: claim `{claim}` is under workload `{workload}`, which is declared \
                     on model `{model}`, not on the claim's subject"
        ),
        ProbabilisticCause::UnresolvedReward { claim, reward, .. } => format!(
            "{message}: claim `{claim}` names reward `{reward}`, which no operation of its \
                     model declares"
        ),
        ProbabilisticCause::AmbiguousReward { claim, reward, .. } => format!(
            "{message}: claim `{claim}` names reward `{reward}`, which its model declares \
                     with different value types"
        ),
        ProbabilisticCause::UnitMismatch {
            claim,
            threshold,
            reward,
            ..
        } => format!(
            "{message}: a threshold of claim `{claim}` has dimension `{threshold}`, not \
                     the reward's `{reward}`"
        ),
        ProbabilisticCause::FractionBound { claim, .. } => format!(
            "{message}: a fraction compared in an event of claim `{claim}` must be an \
                     exact rational strictly between 0 and 1"
        ),
        ProbabilisticCause::ThresholdNotLiteral { claim, .. } => format!(
            "{message}: a threshold of claim `{claim}` must be a literal of the type of \
                     the measure it bounds"
        ),
        ProbabilisticCause::OverNotObjectType {
            claim, parameter, ..
        } => format!(
            "{message}: the `over` parameter `{parameter}` of claim `{claim}` must have \
                     an object type of the claim's model"
        ),
        ProbabilisticCause::NotStatePredicate { claim, .. } => format!(
            "{message}: an operand of the reachability event of claim `{claim}` must be a \
                     `holds(..)` state predicate"
        ),
    }
}

/// Stage 6: FR-326: name what the `TemporalTrace` check refused.
fn check_message_temporal(message: String, cause: &CheckCause) -> String {
    let CheckCause::Temporal(cause) = cause else {
        return message;
    };
    match cause.as_ref() {
        TemporalCause::ProfileSelection {
            alias,
            selected,
            found,
            ..
        } if found.is_empty() => {
            let selection = if selected.is_empty() {
                "no profile".to_owned()
            } else {
                format!("`{}`", selected.join("`, `"))
            };
            format!(
                "{message}: the clause's `using` alias `{alias}` selects {selection}, \
                         which is no temporal profile"
            )
        }
        TemporalCause::ProfileSelection { alias, found, .. } => format!(
            "{message}: the clause's `using` alias `{alias}` selects {} temporal profiles: {}",
            found.len(),
            found.join(", ")
        ),
        TemporalCause::MissingInterval { .. } => {
            format!("{message}: the operator needs a closed interval under this profile")
        }
        TemporalCause::OpenInterval { .. } => {
            format!("{message}: this profile admits no `[a,*]` interval")
        }
        TemporalCause::Multiple { causes } => format!(
            "{message}: multiple temporal faults in source order ({})",
            causes.len()
        ),
        TemporalCause::InvertedInterval { lower, upper, .. } => {
            format!("{message}: the interval [{lower},{upper}] has a > b")
        }
        TemporalCause::ParameterType { parameter, .. } => {
            format!("{message}: the type of `{parameter}` does not resolve")
        }
        TemporalCause::TriggerType { parameter, .. } => format!(
            "{message}: the type of `on each` parameter `{parameter}` is not the type of \
                     the `over` parameter"
        ),
        TemporalCause::DuplicateTrigger { name, .. } => format!(
            "{message}: the `on each` parameter `{name}` repeats the `over` parameter's name"
        ),
        TemporalCause::DuplicateCapture { name, .. } => format!(
            "{message}: the capture `{name}` repeats the name of the `over` parameter, \
                     the `on each` parameter or an earlier capture"
        ),
        TemporalCause::UnknownReleaseTaskSet {
            name, operation, ..
        } => format!("{message}: the release on `{operation}` names no task set `{name}`"),
        TemporalCause::UnknownReleaseTask { task_set, task, .. } => {
            format!("{message}: the release names no task `{task}` of task set `{task_set}`")
        }
        TemporalCause::UnresolvedReleaseOperation { name, .. } => {
            format!("{message}: the release operation `{name}` names no model operation")
        }
        TemporalCause::AmbiguousReleaseOperation { name, .. } => {
            format!("{message}: the release operation `{name}` names operations of several types")
        }
        TemporalCause::DuplicateRelease {
            task_set,
            task,
            operation,
            ..
        } => format!(
            "{message}: `{operation}` already releases task `{task}` of task set `{task_set}`"
        ),
        TemporalCause::UnknownModeSwitchTaskSet {
            name, operation, ..
        } => format!("{message}: the mode switch on `{operation}` names no task set `{name}`"),
        TemporalCause::UnresolvedModeSwitchOperation { name, .. } => {
            format!("{message}: the mode switch operation `{name}` names no model operation")
        }
        TemporalCause::AmbiguousModeSwitchOperation { name, .. } => format!(
            "{message}: the mode switch operation `{name}` names operations of several types"
        ),
        TemporalCause::DuplicateModeSwitch {
            task_set,
            operation,
            ..
        } => {
            format!("{message}: `{operation}` already switches task set `{task_set}` to `hi` mode")
        }
        TemporalCause::UnresolvedFairnessOperation { name, .. } => {
            format!("{message}: the fairness operation `{name}` names no model operation")
        }
        TemporalCause::AmbiguousFairnessOperation { name, .. } => {
            format!("{message}: the fairness operation `{name}` names operations of several types")
        }
        TemporalCause::FairnessUnderBoundedProfile { .. } => {
            format!("{message}: this profile admits no fairness constraint")
        }
        TemporalCause::AggregateModelSubject { .. } => {
            format!("{message}: aggregate terms require a trace subject")
        }
        TemporalCause::InvalidAggregateValue { .. } => {
            format!("{message}: an aggregate literal is outside its admitted range")
        }
        TemporalCause::InvalidAggregateWindow { .. } => {
            format!("{message}: the aggregate window has a > b")
        }
        TemporalCause::AggregateWindowKindMismatch { .. } => {
            format!("{message}: the aggregate window bound has the wrong kind for this profile")
        }
        TemporalCause::AggregateProfileUnsupported { .. } => {
            format!("{message}: this temporal profile admits no aggregate window")
        }
        TemporalCause::NotEmitted { name, .. } => {
            format!("{message}: `temporal {name}` checks but is not emitted yet")
        }
        TemporalCause::TimedIntervalNotChecked { .. } => {
            format!("{message}: a timed interval in a hyper clause is not checked yet")
        }
        TemporalCause::TimedIntervalUnderStepCount { .. } => {
            format!("{message}: a timed interval where the clause counts steps or ticks")
        }
        TemporalCause::ProtocolFairnessNotEmitted { constraint, .. } => format!(
            "{message}: the fairness constraint names a target of protocol `{}`, \
                     which is not emitted yet",
            constraint.protocol()
        ),
        TemporalCause::InvalidTimedInterval { reason, .. } => {
            format!("{message}: the timed interval is invalid: {reason}")
        }
        TemporalCause::ModelTimeOnUntimedModel { model, .. } => {
            format!(
                "{message}: `model-time` under `filament.temporal.timed/v1` over \
                         `{model}`, which has no time member; a step-counted claim over this \
                         model is written under a step profile"
            )
        }
        TemporalCause::UnitlessTimedBound { .. } => {
            format!("{message}: a `model-time` interval bound needs a time unit")
        }
        TemporalCause::ZeroDenominator { .. } => {
            format!("{message}: an interval bound has a zero denominator")
        }
        TemporalCause::TimeQuantity { cause, .. } => match &**cause {
            TimeUnitCause::NoTimeDimension { .. } => {
                format!("{message}: the unit graph has no base dimension `Time`")
            }
            TimeUnitCause::UnknownUnit { name } => {
                format!("{message}: the unit graph has no unit `{name}`")
            }
            TimeUnitCause::NotTimeDimension { name } => {
                format!("{message}: `{name}` is not a unit of the dimension `Time`")
            }
            TimeUnitCause::AffineUnit { name, offset } => {
                format!("{message}: the time unit `{name}` has the offset {offset}")
            }
            TimeUnitCause::OtherTimeDimension { name } => format!(
                "{message}: `{name}` is a unit of another `Time` dimension than the model's"
            ),
            TimeUnitCause::Stopped(_) => format!("{message}: the time unit read stopped"),
        },
        TemporalCause::Stopped(_) => format!("{message}: the temporal check stopped"),
        TemporalCause::TimedProfileModelSteps { .. } => format!(
            "{message}: the timed profile counts time units of the model's time source, \
                     not steps; a step-counted claim over this model is written under the \
                     event-position or infinite-trace profile with `clock \"model-steps\"`"
        ),
        TemporalCause::ModelClockName { clock, .. } => format!(
            "{message}: `clock \"{clock}\"` over a model subject; the clock of a model \
                     claim is `model-steps` or `model-time`"
        ),
        TemporalCause::ClockRoleSpellsTick { role, profile, .. } => format!(
            "{message}: the clock role `{role}` spells a time unit or a model binding \
                     name, but under `{}` one tick is {}; name the role otherwise",
            profile.identity(),
            profile.tick()
        ),
        TemporalCause::TimedTraceSubject { .. } => {
            format!("{message}: a timed clause over snapshots is not checked yet")
        }
        TemporalCause::ModelTimeOnTraceSubject { .. } => format!(
            "{message}: `model-time` over a record trace subject, which has no model \
                     time source"
        ),
        TemporalCause::ClockSelection {
            fault,
            clock,
            declaration,
            profile,
            ..
        } => {
            let profile = profile.identity();
            match fault {
                ClockSelectionFault::MissingClockSelection => format!(
                    "{message}: clock \"{clock}\" used by {declaration} under {profile} \
                             has no configuration; add \"{clock}\" to the request's clocks member"
                ),
                ClockSelectionFault::ClockKindMismatch { supplied } => format!(
                    "{message}: clock \"{clock}\" is a {supplied} configuration but \
                             {declaration} uses {profile}, which needs timed"
                ),
                ClockSelectionFault::UnknownClockUnit { unit } => format!(
                    "{message}: clock \"{clock}\" used by {declaration} under {profile} \
                             names the unit \"{unit}\", which the program unit does not declare"
                ),
                ClockSelectionFault::ClockUnitDimension { unit } => format!(
                    "{message}: clock \"{clock}\" used by {declaration} under {profile} \
                             names the unit \"{unit}\", which is not a unit of the dimension Time"
                ),
            }
        }
        cause @ (TemporalCause::TimedFacetRequired { .. }
        | TemporalCause::DuplicateTimeSource { .. }
        | TemporalCause::MissingTimedModel { .. }
        | TemporalCause::InvalidTimeOwner { .. }
        | TemporalCause::AmbiguousTimedModel { .. }
        | TemporalCause::UrgencyWithoutTimeSource { .. }
        | TemporalCause::TimeInvariantWithoutTimeSource { .. }
        | TemporalCause::AmbiguousTimedDeclaration { .. }
        | TemporalCause::TimedStateObject { .. }
        | TemporalCause::ClockWithoutDenseTime { .. }
        | TemporalCause::ClockReadOutsideConstraint { .. }
        | TemporalCause::ClockReadingCycle { .. }
        | TemporalCause::ClockComparison { .. }
        | TemporalCause::NegativeClockConstant { .. }
        | TemporalCause::ClockBoundNotConstant { .. }
        | TemporalCause::NotAPlaceExpression { .. }
        | TemporalCause::ClockWrite { .. }
        | TemporalCause::TimeInvariantShape { .. }
        | TemporalCause::ConflictingClockWrite { .. }
        | TemporalCause::ClockPresenceUnwritten { .. }
        | TemporalCause::UnprovedPresence { .. }
        | TemporalCause::PresenceNotChecked { .. }
        | TemporalCause::SelectionNotChecked { .. }
        | TemporalCause::UnknownClock { .. }
        | TemporalCause::UrgentOperation { .. }
        | TemporalCause::UrgentGuardReadsClock { .. }
        | TemporalCause::TimedPredicate { .. }
        | TemporalCause::TimedModelNotEmitted { .. }
        | TemporalCause::ExcludedClauseForm { .. }
        | TemporalCause::MalformedTimeUnit { .. }
        | TemporalCause::InvalidTickPeriod { .. }
        | TemporalCause::MissingTickOperation { .. }
        | TemporalCause::AmbiguousTickOperation { .. }
        | TemporalCause::InvalidTaskSet { .. }
        | TemporalCause::DuplicateTask { .. }
        | TemporalCause::DuplicateTaskSet { .. }
        | TemporalCause::MissingTaskSet { .. }
        | TemporalCause::UnknownResponseTask { .. }) => check_message_timed_model(message, cause),
    }
}

/// Stage 6, continued: timed model, clock place and task set causes.
fn check_message_timed_model(message: String, cause: &TemporalCause) -> String {
    match cause {
        TemporalCause::TimedFacetRequired { owner, .. } => format!(
            "{message}: `{owner}` is a timed declaration, which needs the \
                     `filament.temporal.complete/v1` layer"
        ),
        TemporalCause::DuplicateTimeSource { model, .. } => {
            format!("{message}: model `{model}` already has a time source")
        }
        TemporalCause::MissingTimedModel { name, .. } => {
            format!("{message}: the time source cannot resolve `{name}`")
        }
        TemporalCause::InvalidTimeOwner { name, .. } => {
            format!("{message}: `{name}` is not an object type of the selected model")
        }
        TemporalCause::AmbiguousTimedModel { name, .. } => {
            format!("{message}: the time source names more than one admitted model `{name}`")
        }
        TemporalCause::UrgencyWithoutTimeSource { .. } => {
            format!("{message}: `urgent when` needs a model with a time source")
        }
        TemporalCause::TimeInvariantWithoutTimeSource { .. } => {
            format!("{message}: a time invariant needs a model with a time source")
        }
        TemporalCause::AmbiguousTimedDeclaration { .. } => format!(
            "{message}: the unit has several time sources, so a time invariant or \
                     `urgent` declaration names no one model"
        ),
        TemporalCause::TimedStateObject { ambiguous, .. } => {
            if *ambiguous {
                format!("{message}: the timed model's populations range over several object types")
            } else {
                format!("{message}: the timed model's populations range over no object type")
            }
        }
        TemporalCause::ClockWithoutDenseTime { field, .. } => {
            format!("{message}: the clock `{field}` needs a `dense` time source")
        }
        TemporalCause::ClockReadOutsideConstraint { .. } => {
            format!("{message}: a clock is read only as the clock of an atomic clock constraint")
        }
        TemporalCause::ClockReadingCycle { cycle, .. } => format!(
            "{message}: the unfolding of {} reaches a value that is not a constant",
            cycle.join(" -> ")
        ),
        TemporalCause::ClockComparison { .. } => {
            format!("{message}: a clock constraint compares a clock with a constant")
        }
        TemporalCause::NegativeClockConstant { .. } => {
            format!("{message}: a clock constant is non-negative")
        }
        TemporalCause::ClockBoundNotConstant { .. } => {
            format!("{message}: a clock is compared with a time quantity literal")
        }
        TemporalCause::NotAPlaceExpression { .. } => {
            format!("{message}: a `Clock` argument or result is a place expression, not a value")
        }
        TemporalCause::ClockWrite { .. } => format!(
            "{message}: the one write to a clock is a reset of a clock of the frame \
                     to a constant"
        ),
        TemporalCause::TimeInvariantShape { .. } => format!(
            "{message}: a `min` constraint on clocks is no upper bound a time \
                     invariant states"
        ),
        TemporalCause::ConflictingClockWrite { .. } => format!(
            "{message}: a postcondition writes a clock place or clock collection \
                     at most once"
        ),
        TemporalCause::ClockPresenceUnwritten { .. } => format!(
            "{message}: a postcondition requires a clock place present that it \
                     does not write, though the precondition establishes it absent"
        ),
        TemporalCause::UnprovedPresence { .. } => format!(
            "{message}: `value(p)` of a guarded clock place is read only where \
                     `present(p)` holds"
        ),
        TemporalCause::PresenceNotChecked { .. } => format!(
            "{message}: `present(p)` of a guarded clock place is not checked in \
                     this position yet"
        ),
        TemporalCause::SelectionNotChecked { .. } => format!(
            "{message}: a selector `p[s]` of a clock place is checked only inside `ref` \
                     yet"
        ),
        TemporalCause::UnknownClock { .. } => {
            format!("{message}: a time invariant bounds a clock of `self`")
        }
        TemporalCause::UrgentOperation {
            name, ambiguous, ..
        } => {
            if *ambiguous {
                format!("{message}: the urgent operation `{name}` resolves more than once")
            } else {
                format!("{message}: the urgent operation `{name}` names no operation")
            }
        }
        TemporalCause::UrgentGuardReadsClock { clock, .. } => {
            format!("{message}: the urgent operation's guard reads the clock `{clock}`")
        }
        TemporalCause::TimedPredicate { .. } => {
            format!("{message}: a timed model's predicate does not check")
        }
        TemporalCause::TimedModelNotEmitted { model, member, .. } => format!(
            "{message}: timed model `{model}` is not written to the checked package \
                     yet: {}",
            member.description()
        ),
        TemporalCause::ExcludedClauseForm { model, form, .. } => format!(
            "{message}: timed model `{model}` has a clause form the checked package \
                     excludes: {}",
            form.description()
        ),
        TemporalCause::MalformedTimeUnit { name, .. } => {
            format!("{message}: the time unit `{name}` has a zero scale")
        }
        TemporalCause::InvalidTickPeriod { .. } => {
            format!("{message}: a tick period must be positive")
        }
        TemporalCause::MissingTickOperation { name, .. } => {
            format!("{message}: the tick operation `{name}` names no operation of the model")
        }
        TemporalCause::AmbiguousTickOperation { name, .. } => {
            format!("{message}: the tick operation `{name}` resolves more than once")
        }
        TemporalCause::InvalidTaskSet { task_set, .. } => {
            format!("{message}: task set `{task_set}` breaks a rule of the task model")
        }
        TemporalCause::DuplicateTask { task_set, task, .. } => {
            format!("{message}: task set `{task_set}` already declares a task `{task}`")
        }
        TemporalCause::DuplicateTaskSet { name, .. } => {
            format!("{message}: the unit already declares a task set `{name}`")
        }
        TemporalCause::MissingTaskSet { claim, name, .. } => {
            format!("{message}: claim `{claim}` names no task set `{name}`")
        }
        TemporalCause::UnknownResponseTask {
            claim,
            task_set,
            task,
            ..
        } => format!("{message}: claim `{claim}` names no task `{task}` of task set `{task_set}`"),
        // The caller delegates only the variants above.
        _ => message,
    }
}

pub(super) fn source_diagnostics_message(diagnostics: &[CompleteDiagnostic]) -> String {
    if diagnostics.is_empty() {
        return "no source diagnostic recorded".to_owned();
    }
    diagnostics
        .iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join("\n")
}

/// A parameter list in source syntax: `(Boolean, Int[0, 3])`.
fn signature_source(parameters: &[filament_exact::ValueType]) -> String {
    let parameters: Vec<String> = parameters.iter().map(value_type_source).collect();
    format!("({})", parameters.join(", "))
}

/// A value type in source syntax, with the bounds and modes the type
/// declares. A record, tuple, union, enum or reference type carries only
/// opaque identity digests, never a declared name, so it spells its kind and
/// identity (`Composite[<node key>]`, `Reference[<effective id>]`) and an
/// enum its kind alone.
fn value_type_source(value_type: &filament_exact::ValueType) -> String {
    use filament_exact::{CollectionKind, RoundingMode, ValueType};
    // This spelling feeds `Display` text of a refusal, which has no caller
    // bounds: the fixed diagnostic limits apply.
    let spelling = diagnostic_spelling();
    let spell_int = |interval: &filament_exact::IntegerInterval| {
        unspelled(fsl_foundation::diagnostic::spell_int(interval, &spelling))
    };
    let spell_decimal = |decimal: &filament_exact::DecimalType| {
        unspelled(fsl_foundation::diagnostic::spell_decimal(
            decimal, &spelling,
        ))
    };
    let spell_rational = |domain: &filament_exact::RationalDomain| {
        unspelled(fsl_foundation::diagnostic::spell_rational(
            domain, &spelling,
        ))
    };
    let unit_spelling = |unit: &filament_exact::UnitId| {
        unspelled(fsl_foundation::diagnostic::unit_spelling(unit, &spelling))
    };
    /// A piece of the spelling: literal text, or a type still to spell.
    enum Piece<'a> {
        Text(String),
        Type(&'a ValueType),
    }
    // The spelling is written from an explicit heap stack, so a type of any
    // depth runs on a small native stack.
    let mut out = String::new();
    let mut pending = vec![Piece::Type(value_type)];
    while let Some(piece) = pending.pop() {
        let value_type = match piece {
            Piece::Text(text) => {
                out.push_str(&text);
                continue;
            }
            Piece::Type(value_type) => value_type,
        };
        let spelled = match value_type {
            ValueType::Map(map) => {
                let tail = match map.bound() {
                    Some(bound) => format!(">[{}, {}]", bound.minimum(), bound.maximum()),
                    None => ">".to_owned(),
                };
                pending.push(Piece::Text(tail));
                pending.push(Piece::Type(map.values()));
                pending.push(Piece::Text(", ".to_owned()));
                pending.push(Piece::Type(map.key()));
                pending.push(Piece::Text("Map<".to_owned()));
                continue;
            }
            ValueType::Option(inner) => {
                pending.push(Piece::Text(">".to_owned()));
                pending.push(Piece::Type(inner));
                pending.push(Piece::Text("Option<".to_owned()));
                continue;
            }
            ValueType::Collection(collection) => {
                let kind = match collection.kind() {
                    CollectionKind::Sequence => "Sequence",
                    CollectionKind::Set => "Set",
                    CollectionKind::Bag => "Bag",
                    CollectionKind::OrderedSet => "OrderedSet",
                };
                let tail = match collection.bound() {
                    Some(bound) => format!(">[{}, {}]", bound.minimum(), bound.maximum()),
                    None => ">".to_owned(),
                };
                pending.push(Piece::Text(tail));
                pending.push(Piece::Type(collection.element()));
                pending.push(Piece::Text(format!("{kind}<")));
                continue;
            }
            ValueType::Boolean => "Boolean".to_owned(),
            ValueType::Integer => "Integer".to_owned(),
            ValueType::Int(interval) => spell_int(interval),
            ValueType::Rational(domain) => spell_rational(domain),
            ValueType::Decimal(decimal) => spell_decimal(decimal),
            ValueType::Float(float) => {
                let bare = format!("Float{}", float.width().bits());
                match float.rounding() {
                    RoundingMode::Exact => bare,
                    mode => format!("{bare}[{}]", mode.as_str()),
                }
            }
            ValueType::Quantity(unit) => format!("Quantity[{}]", unit_spelling(unit)),
            ValueType::BoundedQuantity(bounded) => {
                format!("BoundedQuantity[{}]", unit_spelling(bounded.unit()))
            }
            // FR-497: `Quantity<unit, carrier>`, the rounding mode written
            // inside the carrier bracket.
            ValueType::CarriedQuantity(carried) => {
                let carrier = match carried.carrier() {
                    filament_exact::QuantityCarrier::Decimal(decimal) => {
                        carrier_with_mode(&spell_decimal(decimal), decimal.rounding())
                    }
                    filament_exact::QuantityCarrier::Integer { domain, rounding } => {
                        carrier_with_mode(&spell_int(domain), *rounding)
                    }
                    // A Rational[..] carrier names no mode (FR-497).
                    filament_exact::QuantityCarrier::Rational(domain) => spell_rational(domain),
                };
                format!("Quantity<{}, {carrier}>", unit_spelling(carried.unit()))
            }
            ValueType::Text(text) => format!(
                "Text[{}, {}; {}]",
                text.min(),
                text.max(),
                text.profile().as_str()
            ),
            ValueType::String => "String".to_owned(),
            ValueType::Bytes => "Bytes".to_owned(),
            ValueType::JsonObject => "JsonObject".to_owned(),
            ValueType::Uuid => "Uuid".to_owned(),
            ValueType::Timestamp => "Timestamp".to_owned(),
            ValueType::Enum(_) => "Enum".to_owned(),
            ValueType::Composite(key) => format!("Composite[{}]", unspelled(spelling.key(key))),
            ValueType::Reference(id) => format!("Reference[{}]", effective_spelling(id)),
            ValueType::Population(Some(maximum)) => format!("Population<_>[{maximum}]"),
            ValueType::Population(None) => "Population<_>".to_owned(),
            ValueType::ClockReference => "Reference<Clock>".to_owned(),
        };
        out.push_str(&spelled);
    }
    out
}

/// `Decimal[..; mode]` or `Int[..; mode]`: `bracketed` (`Name[..]`) with the
/// rounding mode written as its last bracket member (FR-497).
fn carrier_with_mode(bracketed: &str, mode: filament_exact::RoundingMode) -> String {
    let inner = bracketed.strip_suffix(']').unwrap_or(bracketed);
    format!("{inner}; {}]", mode.as_str())
}

/// A structural spelling of an effective identity: its original declaration.
pub(crate) fn effective_spelling(id: &filament_exact::EffectiveId) -> String {
    let original = id.original();
    format!("{}/{}", original.package(), original.node())
}

mod detail;
#[cfg(test)]
mod tests;

/// The spelling of refusal `Display` text, which has no caller bounds: the
/// fixed serde wire limits apply (diagnostic text only, never a wire value).
fn diagnostic_spelling() -> fsl_foundation::diagnostic::Spelling<'static> {
    let (bounds, storage) = crate::shared_wire::serde_context();
    fsl_foundation::diagnostic::Spelling::new(bounds, storage)
}

/// A spelled diagnostic value, or a fixed phrase when the value exceeds the
/// fixed diagnostic limits.
fn unspelled(spelled: Result<String, filament_exact::Stop>) -> String {
    spelled.unwrap_or_else(|_| "<a value beyond the diagnostic spelling limits>".to_owned())
}

fn spelled_integer(value: &filament_exact::Integer) -> String {
    unspelled(diagnostic_spelling().integer(value))
}

fn spelled_rational(value: &filament_exact::Rational) -> String {
    unspelled(diagnostic_spelling().rational(value))
}

/// What a dimension-equivalence refusal retains, as its diagnostic names it.
fn spelled_retained(retained: &fsl_semantics::check::EquivalenceRetained) -> String {
    use fsl_semantics::check::EquivalenceRetained;
    match retained {
        EquivalenceRetained::Declaration {
            dimensions: [first, second],
            ..
        } => format!("{first} ~ {second}"),
        EquivalenceRetained::Dimension { name, .. } | EquivalenceRetained::Unit { name } => {
            name.clone()
        }
        EquivalenceRetained::Value(value) => spelled_rational(value),
    }
}
