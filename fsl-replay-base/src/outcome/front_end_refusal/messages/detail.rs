// SPDX-License-Identifier: AGPL-3.0-or-later
//! The words for the parts of a check refusal a message names: each is written
//! from the refusal's typed fields in the author's spelling, never from a
//! value's `Debug` text.

use filament_checked::key::DeclarationKey;
use filament_semantic_value::location::ExpressionOwner as Origin;
use fsl_semantics::check::{
    AbstractionKey, AbstractionNodeRefusal, AbstractionRefusal, AuthoredBinding, ChannelEnd,
    CompositionName, CompositionRefusal, ConfidenceFault, DelayFault, GuaranteeName,
    GuaranteeRefusal, HybridCause, InductionName, InductionRefusal, JoinFault, MalformedEntry,
    MalformedMember, MalformedReason as HybridMalformedReason, ModelFamily, PreconditionSite,
    RustMember, SlotKind, TimeUnitCause, TypeFormFault, WeightOwner,
};

use ix_trace_rs::implements;

use super::value_type_source;

/// The last segment of a declaration's node identity: the name the author
/// wrote for it.
fn node_name(node: &str) -> &str {
    node.rsplit(['/', ':']).next().unwrap_or(node)
}

/// A declaration key as the author names it: `` `orders` of `example/shop` ``.
pub(super) fn declaration_text(key: &DeclarationKey) -> String {
    format!("`{}` of `{}`", node_name(&key.node), key.package)
}

/// What an abstraction binding binds, by kind and name.
fn abstraction_key_text(key: &AbstractionKey) -> String {
    match key {
        AbstractionKey::Object(key) => format!("the object type {}", declaration_text(key)),
        AbstractionKey::Population(key) => format!("the population {}", declaration_text(key)),
        AbstractionKey::Relationship(key) => format!("the relationship {}", declaration_text(key)),
        AbstractionKey::Frame(key) => format!(
            "the operation `{}::{}` of `{}`",
            node_name(&key.declaring.node),
            key.operation.as_str(),
            key.declaring.package
        ),
    }
}

fn binding_text(binding: &AuthoredBinding) -> String {
    match binding {
        AuthoredBinding::Object { key, .. } => format!("object type {}", declaration_text(key)),
        AuthoredBinding::ObjectWithViews { key, .. } => {
            format!("object type {}", declaration_text(key))
        }
        AuthoredBinding::Population { key, .. } => {
            format!("population {}", declaration_text(key))
        }
        AuthoredBinding::Relationship { key, .. } => {
            format!("relationship {}", declaration_text(key))
        }
        AuthoredBinding::Frame { key, .. } => format!(
            "operation `{}::{}`",
            node_name(&key.declaring.node),
            key.operation.as_str()
        ),
        AuthoredBinding::FrameWithViews { key, .. } => format!(
            "operation `{}::{}`",
            node_name(&key.declaring.node),
            key.operation.as_str()
        ),
    }
}

#[implements("FSpec-FR-450-AC-8")]
fn malformed_entry_text(entry: &MalformedEntry) -> String {
    match entry {
        MalformedEntry::ReceiverParameter { parameter, rust } => format!(
            "parameter `{}` is bound to the Rust receiver `{}`",
            parameter.as_str(),
            rust.as_str()
        ),
        MalformedEntry::NotAnObjectType => "the key names no object type".to_owned(),
        MalformedEntry::NotAPopulation => "the key names no population".to_owned(),
        MalformedEntry::NotARelationship => "the key names no relationship".to_owned(),
        MalformedEntry::MissingRelationshipSelector(selector) => {
            format!("the relationship binding omits its `{selector}` selector")
        }
        MalformedEntry::DuplicateRelationshipSelector(selector) => {
            format!("the relationship binding repeats its `{selector}` selector")
        }
        MalformedEntry::UnexpectedRelationshipPosition(selector) => {
            format!("the unordered relationship end has an unexpected `{selector}` selector")
        }
        MalformedEntry::UnknownField(field) => {
            format!("the object type declares no field `{}`", field.as_str())
        }
        MalformedEntry::UnknownParameter(parameter) => {
            format!(
                "the operation declares no parameter `{}`",
                parameter.as_str()
            )
        }
        MalformedEntry::OmittedParameter(parameter) => {
            format!(
                "the declared parameter `{}` is not bound",
                parameter.as_str()
            )
        }
        MalformedEntry::DuplicateEntry(name) => format!("`{}` is bound twice", name.as_str()),
        MalformedEntry::SharedRustParameter {
            first,
            second,
            rust,
        } => format!(
            "parameters `{}` and `{}` are both bound to the Rust parameter `{}`",
            first.as_str(),
            second.as_str(),
            rust.as_str()
        ),
        MalformedEntry::UnknownValueMember(member) => {
            format!("the value type declares no member `{}`", member.as_str())
        }
        MalformedEntry::DuplicateValueMember(member) => {
            format!("value member `{}` is mapped twice", member.as_str())
        }
        MalformedEntry::DuplicateTuplePosition(position) => {
            format!("tuple position `{position}` is mapped twice")
        }
        MalformedEntry::UnknownTuplePosition(position) => {
            format!("the tuple declares no position `{position}`")
        }
        MalformedEntry::ResultViewForUnit => "the operation has no result value to view".to_owned(),
    }
}

fn node_refusal_text(refusal: &AbstractionNodeRefusal) -> String {
    match refusal {
        AbstractionNodeRefusal::NotAnObjectTypeNode { key } => format!(
            "{} is no object type of an admitted domain package",
            declaration_text(key)
        ),
        AbstractionNodeRefusal::NotAPopulationNode { key } => {
            format!(
                "{} is no population of an admitted domain package",
                declaration_text(key)
            )
        }
        AbstractionNodeRefusal::NotARelationshipNode { key } => {
            format!(
                "{} is no relationship node of an admitted domain package",
                declaration_text(key)
            )
        }
        AbstractionNodeRefusal::EmptyRustSegment { spelling } => {
            format!("the Rust path \"{spelling}\" has an empty segment")
        }
        AbstractionNodeRefusal::Key(refusal) => refusal.to_string(),
        AbstractionNodeRefusal::UnkeyedRelation => {
            "the abstraction relation has no structural key".to_owned()
        }
        AbstractionNodeRefusal::Internal(fault) => internal_text(fault),
    }
}

fn internal_text(fault: &filament_semantic_value::catalog::InternalFault) -> String {
    format!(
        "an internal check invariant is broken ({}: {})",
        fault.stage(),
        fault.invariant()
    )
}

fn guarantee_name(what: GuaranteeName) -> &'static str {
    match what {
        GuaranteeName::Clause => "clause",
        GuaranteeName::Relation => "abstraction relation",
        GuaranteeName::Operation => "operation",
        GuaranteeName::Assumption => "assumption",
    }
}

fn guarantee_text(refusal: &GuaranteeRefusal) -> String {
    match refusal {
        GuaranteeRefusal::MissingName { what, name, .. } => {
            format!("`{name}` names no {}", guarantee_name(*what))
        }
        GuaranteeRefusal::ClauseNotInfiniteTrace { clause, .. } => {
            format!("clause `{clause}` is not an infinite-trace temporal claim")
        }
        GuaranteeRefusal::ClauseNotModelSubject { clause, .. } => {
            format!("clause `{clause}` is not a claim over a model")
        }
        GuaranteeRefusal::ModelAliasMismatch {
            clause,
            clause_alias,
            relation_aliases,
            ..
        } => format!(
            "clause `{clause}` is over model `{clause_alias}`, which the relation does not bind ({})",
            relation_aliases.join(", ")
        ),
        GuaranteeRefusal::AssumptionNotPredicate { name, .. } => {
            format!("assumption `{name}` is not a Boolean predicate")
        }
        GuaranteeRefusal::RustPath {
            member,
            spelling,
            segment,
            ..
        } => {
            let member = match member {
                RustMember::Initial => "initial".to_owned(),
                RustMember::Measure(name) => format!("measure `{name}`"),
            };
            format!(
                "the Rust path \"{spelling}\" of the {member} binding has the invalid segment \"{segment}\""
            )
        }
        GuaranteeRefusal::InvalidBound {
            operation, text, ..
        } => format!("the bound `{text}` of operation `{operation}` is not a valid bound"),
        GuaranteeRefusal::ConflictingProgress { operation, .. } => {
            format!("operation `{operation}` has two progress measures")
        }
        GuaranteeRefusal::ConflictingEnvironment { name, .. } => {
            format!("`{name}` is declared twice in the environment")
        }
        GuaranteeRefusal::NotAbstractionRelation { .. } => {
            "the guarantee names no abstraction relation".to_owned()
        }
        GuaranteeRefusal::RelationNode { reason, .. } => node_refusal_text(reason),
        GuaranteeRefusal::Internal(fault) => internal_text(fault),
    }
}

fn composition_name(what: CompositionName) -> &'static str {
    match what {
        CompositionName::Import => "import",
        CompositionName::Model => "model",
        CompositionName::Profile => "profile",
        CompositionName::Component => "component",
        CompositionName::Clause => "clause",
        CompositionName::Operation => "operation",
        CompositionName::Assumption => "assumption",
    }
}

fn composition_text(refusal: &CompositionRefusal) -> String {
    match refusal {
        CompositionRefusal::MissingName { what, name, .. } => {
            format!("`{name}` names no {}", composition_name(*what))
        }
        CompositionRefusal::ConflictingComponent { name, .. } => {
            format!("component `{name}` is declared twice")
        }
        CompositionRefusal::ConflictingSubject {
            subject,
            first_component,
            second_component,
            ..
        } => format!(
            "components `{first_component}` and `{second_component}` both govern `{subject}`"
        ),
        CompositionRefusal::ConflictingMember { member, .. } => {
            format!("`{member}` is given twice")
        }
        CompositionRefusal::Malformed { reason, member, .. } => {
            let reason = match reason {
                MalformedMember::UndeclaredGuarantee => "names no guarantee of its component",
                MalformedMember::SelfComponent => "relies on its own component",
                MalformedMember::RelyOnLiveness => "relies on a liveness claim",
                MalformedMember::DependsNotLiveness => "depends on a claim that is not liveness",
                MalformedMember::AssumptionNotPredicate => "is not a Boolean predicate",
                MalformedMember::NoGuarantee => "declares no guarantee",
            };
            format!("`{member}` {reason}")
        }
        CompositionRefusal::Internal(fault) => internal_text(fault),
    }
}

fn induction_name(what: InductionName) -> &'static str {
    match what {
        InductionName::Property => "property",
        InductionName::Base => "base",
        InductionName::Step => "step",
        InductionName::Order => "order",
    }
}

#[implements("FR-1064-AC-11")]
fn induction_text(refusal: &InductionRefusal) -> String {
    match refusal {
        InductionRefusal::MissingMember { kind, .. } => {
            format!("the induction has no `{}` member", kind.word())
        }
        InductionRefusal::DuplicateMember { kind, .. } => {
            format!("the induction has two `{}` members", kind.word())
        }
        InductionRefusal::DuplicateName { name, .. } => {
            format!("induction `{name}` is declared twice")
        }
        InductionRefusal::DuplicateProperty { first, second, .. } => {
            format!("inductions `{first}` and `{second}` target the same property")
        }
        InductionRefusal::MissingName { what, name, .. } => {
            format!(
                "the {} `{name}` names no declaration",
                induction_name(*what)
            )
        }
        InductionRefusal::NotPredicate { what, name, .. } => {
            format!("the {} `{name}` is not a predicate", induction_name(*what))
        }
        InductionRefusal::OrderNotWellFounded { name, .. } => {
            format!("the order `{name}` is not well-founded")
        }
        InductionRefusal::Shape { what, name, .. } => format!(
            "the {} `{name}` does not have the shape the induction needs",
            induction_name(*what)
        ),
    }
}

/// The advice for a malformed Rust segment: a dotted segment is a path
/// written with `.`, whose segments `::` separates.
#[ix_trace_rs::string_edge]
fn rust_segment_hint(segment: &str) -> &'static str {
    if segment.contains('.') {
        "; write the path's segments with `::`"
    } else {
        ""
    }
}

/// The declaration an `abstraction`-family refusal is in, with its article.
/// An induction refusal is located at `Origin::TypeDeclaration` named
/// `induction <name>` (the S3 check's induction origin), so it names the
/// `induction` declaration and, from that origin, its name.
pub(super) fn abstraction_declaration_phrase(
    refusal: &AbstractionRefusal,
    origin: &Origin,
) -> String {
    if !matches!(refusal, AbstractionRefusal::Induction(_)) {
        return "an `abstraction` declaration".to_owned();
    }
    let name = match origin {
        Origin::TypeDeclaration { name } => name.strip_prefix("induction "),
        _ => None,
    };
    match name {
        Some(name) => format!("the `induction` declaration `{name}`"),
        None => "an `induction` declaration".to_owned(),
    }
}

/// An `abstraction` refusal, naming the binding and the author's spelling.
#[implements("FSpec-FR-353-AC-7", "FSpec-FR-450-AC-8")]
pub(super) fn abstraction_text(refusal: &AbstractionRefusal) -> String {
    match refusal {
        AbstractionRefusal::Stopped(_) => "the abstraction read stopped".to_owned(),
        AbstractionRefusal::MissingDeclaration { key, package } => format!(
            "{} is not declared by the domain package `{package}`",
            abstraction_key_text(key)
        ),
        AbstractionRefusal::ConflictingBinding { key, first, second } => format!(
            "{} is bound twice, as {} and as {}",
            abstraction_key_text(key),
            binding_text(first),
            binding_text(second)
        ),
        AbstractionRefusal::MalformedDeclaration { key, entry } => format!(
            "the binding of {}: {}",
            abstraction_key_text(key),
            malformed_entry_text(entry)
        ),
        AbstractionRefusal::InvalidRustSpelling { key, segment, .. } => format!(
            "the binding of {} has the invalid Rust segment \"{segment}\"{}",
            abstraction_key_text(key),
            rust_segment_hint(segment)
        ),
        AbstractionRefusal::MissingRequiredValueView {
            key,
            member,
            correction,
            ..
        } => format!(
            "the binding of {} needs a value view for `{}`; {correction}",
            abstraction_key_text(key),
            member.as_str()
        ),
        AbstractionRefusal::ValueViewTypeMismatch {
            key, correction, ..
        } => format!(
            "the binding of {} has a value view with the wrong FSL type; {correction}",
            abstraction_key_text(key)
        ),
        AbstractionRefusal::InvalidAdapter { key, component, .. } => format!(
            "{} has an invalid {component} selection",
            abstraction_key_text(key),
        ),
        AbstractionRefusal::ConflictingField {
            key,
            field,
            first,
            second,
            ..
        } => format!(
            "the binding of {} maps field `{}` to both \"{}\" and \"{}\"",
            abstraction_key_text(key),
            field.as_str(),
            first.as_str(),
            second.as_str()
        ),
        AbstractionRefusal::ConflictingValueMember {
            key,
            first,
            second,
            rust_name,
            ..
        } => format!(
            "the binding of {} maps value members `{first}` and `{second}` to Rust member \"{rust_name}\"",
            abstraction_key_text(key)
        ),
        AbstractionRefusal::UnresolvedName { package, name, .. } => match package {
            Some(package) => format!("`{name}` names no declaration of `{package}`"),
            None => format!("`{name}` names no declaration"),
        },
        AbstractionRefusal::Internal(fault) => internal_text(fault),
        AbstractionRefusal::Guarantee(refusal) => guarantee_text(refusal),
        AbstractionRefusal::Composition(refusal) => composition_text(refusal),
        AbstractionRefusal::Induction(refusal) => induction_text(refusal),
        AbstractionRefusal::RelationNodes(refusal) => node_refusal_text(refusal),
    }
}

/// A time unit that is not one: the unit's name and why.
pub(super) fn time_unit_text(cause: &TimeUnitCause) -> String {
    match cause {
        TimeUnitCause::Stopped(_) => "the time unit read stopped".to_owned(),
        TimeUnitCause::NoTimeDimension { .. } => {
            "the unit graph has no base dimension `Time`".to_owned()
        }
        TimeUnitCause::UnknownUnit { name } => format!("the unit graph has no unit `{name}`"),
        TimeUnitCause::NotTimeDimension { name } => {
            format!("`{name}` is not a unit of the dimension `Time`")
        }
        TimeUnitCause::AffineUnit { name, offset } => {
            format!("the time unit `{name}` has the offset {offset}")
        }
        TimeUnitCause::OtherTimeDimension { name } => {
            format!("`{name}` is a unit of another `Time` dimension than the model's")
        }
    }
}

/// A `hybrid` declaration or hybrid claim refusal, naming what the author wrote.
pub(super) fn hybrid_text(cause: &HybridCause) -> String {
    match cause {
        HybridCause::DuplicateHybrid { name, .. } => format!("`hybrid {name}` is declared twice"),
        HybridCause::DuplicateMode { name, .. } => format!("mode `{name}` is declared twice"),
        HybridCause::MissingMode { name, .. } => {
            format!("`{name}` names no mode of the declaration")
        }
        HybridCause::MissingName { name, .. } => format!("`{name}` names no declaration"),
        HybridCause::DuplicateEquation { variable, .. } => {
            format!("the mode gives `{variable}'` two equations")
        }
        HybridCause::MissingEquation { mode, variable, .. } => {
            format!("mode `{mode}` gives `{variable}` no rate equation")
        }
        HybridCause::DuplicateReset { variable, .. } => {
            format!("the reset sets `{variable}` twice")
        }
        HybridCause::Malformed { reason, .. } => match reason {
            HybridMalformedReason::QualifiedEquationName => {
                "an equation's left side is a qualified name; name the variable alone".to_owned()
            }
            HybridMalformedReason::ResetNotConjunction => {
                "a reset is neither `true` nor a conjunction of `x = e` conjuncts".to_owned()
            }
            HybridMalformedReason::ResetConjunctNotVariable => {
                "a reset conjunct does not set a continuous variable".to_owned()
            }
            HybridMalformedReason::PreMisplaced => {
                "`pre(...)` is used outside a reset or over something other than a continuous variable"
                    .to_owned()
            }
            HybridMalformedReason::InvalidName => "a declared name is not an identifier".to_owned(),
        },
        HybridCause::NonBoolean { .. } => "the expression is not Boolean".to_owned(),
        HybridCause::TypeMismatch { .. } => "the expression has the wrong type".to_owned(),
        HybridCause::ZeroDenominator { .. } => "a rational has the denominator 0".to_owned(),
        HybridCause::CalleeForm { form, .. } => format!("a {form} cannot be called here"),
        HybridCause::DuplicateCapture { name, .. } => {
            format!("capture `{name}` is declared twice")
        }
        HybridCause::NotTemporalProfile { alias, .. } => {
            format!("`using {alias}` does not select a temporal profile")
        }
        HybridCause::UnsupportedClock { .. } => {
            "the clock is neither `model-time` nor `model-steps`".to_owned()
        }
        HybridCause::HyperExpression { .. } => {
            "a hyper expression is not admitted in a hybrid claim".to_owned()
        }
        HybridCause::FairnessUnderBoundedProfile { .. } => {
            "a fairness constraint is not admitted under a bounded profile".to_owned()
        }
        HybridCause::ProfileFit { profile, .. } => format!(
            "the interval is not admitted by the profile `{}`",
            profile.identity()
        ),
        HybridCause::InvalidInterval { .. } => {
            "the interval's lower bound is above its upper bound, or it is empty".to_owned()
        }
        HybridCause::TimeQuantity { cause, .. } => time_unit_text(cause),
        HybridCause::CaptureType { fault, .. } => {
            format!("the capture's type does not resolve: {}", type_form_fault_text(fault))
        }
        HybridCause::HorizonOutOfRange { .. } => {
            "the claim reaches past the largest position a run can have".to_owned()
        }
        HybridCause::RateOneHybrid { name, .. } => format!(
            "every continuous variable of `hybrid {name}` has rate 1, so each is a clock; \
             declare the model `time dense` with `Clock` fields instead"
        ),
    }
}

/// Why a written type form does not resolve.
pub(super) fn type_form_fault_text(fault: &TypeFormFault) -> String {
    match fault {
        TypeFormFault::Stopped(_) => "the type form read stopped".to_owned(),
        TypeFormFault::MissingName(name) => format!("`{name}` names no type"),
        TypeFormFault::MissingQualifiedName(_) => "the qualified name names no type".to_owned(),
        TypeFormFault::UnresolvedUnitName { name, .. } => format!("`{name}` names no unit"),
        TypeFormFault::AmbiguousUnitName { name, .. } => {
            format!("`{name}` names more than one unit")
        }
        TypeFormFault::AmbiguousName(name) => format!("`{name}` names more than one type"),
        TypeFormFault::Malformed => "the type is malformed".to_owned(),
        TypeFormFault::IneligibleMapKey => "the map key type cannot be a map key".to_owned(),
        TypeFormFault::EmptyInterval => "the integer interval is empty".to_owned(),
        TypeFormFault::IntegerOutsideI128(_) => {
            "an integer bound is outside the 128-bit range".to_owned()
        }
        TypeFormFault::DenominatorBelowOne => "a denominator is below 1".to_owned(),
        TypeFormFault::MalformedDecimal => "a decimal is malformed".to_owned(),
        TypeFormFault::EmptyTextBounds => "the text length bounds are empty".to_owned(),
        TypeFormFault::EmptyCardinality => "the cardinality bounds are empty".to_owned(),
        TypeFormFault::ClockNotChecked => "a clock type is not checked here".to_owned(),
        TypeFormFault::StepIdentityOutsideCapture => {
            "a step identity type is written outside a capture".to_owned()
        }
        TypeFormFault::UnitArithmetic(_) => "the unit arithmetic is ill-typed".to_owned(),
        TypeFormFault::UnitIdentity(_) => "the unit has no admitted identity".to_owned(),
    }
}

/// Why a `join` list is unsound.
pub(super) fn join_fault_text(fault: &JoinFault) -> String {
    match fault {
        JoinFault::OmitsBranch { branch } => format!("it omits the branch `{branch}`"),
        JoinFault::QuorumBelowOne => "its quorum is below 1".to_owned(),
        JoinFault::QuorumAboveLabels { labels } => {
            format!("its quorum is above its {labels} labels")
        }
        JoinFault::NoLabel => "it names no label".to_owned(),
        JoinFault::NoOutstandingRule => "it has no rule for outstanding branches".to_owned(),
    }
}

/// The end of a channel a role is named for.
pub(super) fn channel_end_word(end: ChannelEnd) -> &'static str {
    match end {
        ChannelEnd::From => "`from`",
        ChannelEnd::To => "`to`",
    }
}

/// The protocol slot a clause fills, as the author writes it.
pub(super) fn slot_word(slot: SlotKind) -> &'static str {
    match slot {
        SlotKind::Constraint => "constraint",
        SlotKind::Condition => "condition",
        SlotKind::Finish => "finish condition",
        SlotKind::Visible => "visibility condition",
        SlotKind::Guard => "guard",
        SlotKind::Invariant => "invariant",
        SlotKind::Variant => "variant",
        SlotKind::Terminal => "terminal condition",
        SlotKind::RelatedEnd => "related end",
        SlotKind::Lifetime => "lifetime",
    }
}

/// Two declaration keys, as the connection's ends.
pub(super) fn ends_text(ends: &[Box<DeclarationKey>; 2]) -> String {
    format!(
        "{} -> {}",
        declaration_text(&ends[0]),
        declaration_text(&ends[1])
    )
}

/// The type an attempt binder reads, or `no result`.
pub(super) fn optional_type_text(value_type: Option<&filament_exact::ValueType>) -> String {
    value_type.map_or_else(|| "no result".to_owned(), value_type_source)
}

/// What carries a weight.
pub(super) fn weight_owner_text(owner: &WeightOwner) -> String {
    match owner {
        WeightOwner::Parameter {
            operation,
            parameter,
        } => format!("`{operation}({parameter})`"),
        WeightOwner::Workload {
            workload,
            operation,
        } => format!("workload `{workload}`'s weight of `{operation}`"),
    }
}

/// Why a delay is malformed.
pub(super) fn delay_fault_text(fault: DelayFault) -> &'static str {
    match fault {
        DelayFault::NonPositiveRate => "its rate is not positive",
        DelayFault::UniformRange => "its uniform range is empty",
        DelayFault::NegativeDelay => "a delay is negative",
        DelayFault::RepeatedDelay => "a delay value is listed twice",
        DelayFault::NonPositiveWeight => "a weight is not positive",
        DelayFault::RepeatedDeclaration => "the operation has two delays",
    }
}

/// Which confidence parameter is omitted or repeated.
pub(super) fn confidence_fault_text(fault: &ConfidenceFault) -> String {
    match fault {
        ConfidenceFault::Omitted(name) => format!("`{name}` is omitted"),
        ConfidenceFault::Repeated(name) => format!("`{name}` is given twice"),
    }
}

/// A precondition by its name, or by its `requires` position.
pub(super) fn precondition_text(site: &PreconditionSite) -> String {
    match site {
        PreconditionSite::Clause(name) => format!("`{name}`"),
        PreconditionSite::Requires(index) => format!("`requires` #{}", index + 1),
    }
}

/// Reward arguments as `name = value` pairs.
pub(super) fn arguments_text(arguments: &[(String, String)]) -> String {
    arguments
        .iter()
        .map(|(name, value)| format!("{name} = {value}"))
        .collect::<Vec<_>>()
        .join(", ")
}

/// The construct a model gate refused, as a noun phrase with its article.
pub(super) fn model_family_phrase(family: ModelFamily) -> &'static str {
    match family {
        ModelFamily::Abstraction => "an `abstraction` declaration",
        ModelFamily::Guarantee => "a `guarantee` declaration",
        ModelFamily::Composition => "a `composition` declaration",
        ModelFamily::OperationBody => "an operation body",
        ModelFamily::DispatchCall => "a dispatch call",
        ModelFamily::Lookup => "a lookup",
    }
}
