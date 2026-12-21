// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-300: static model-expression decisions under the enclosing S3 context.

use crate::check::Edge;
use filament_checked::node::NodeKind;
use filament_exact::{
    CardinalityBound, CollectionKind, CollectionType, IllTypedCause, Presence, Stop, ValueType,
};
use filament_semantic_value::absence::AbsenceMode;
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::location::ExpressionLocation as Location;
use fsl_forms::{ClauseKind, TypeForm};
use fsl_foundation::diagnostic::{StageFailure, Staged};
use ix_trace_rs::implements;

use super::check::Scope;
use super::exact_ops::Exact;
use super::check::UntypedKind;
use super::navigation::Navigable;
use super::refusal::internal::semantic_stage;
use super::refusal::{AmbiguousMember, CheckCause, MemberCandidate, SemanticCheckRefusal};
use super::source_facts::NodeDraft;
use crate::family::{CheckContext, CheckOutcome, FamilyContract, FamilyKind};
use filament_checked::node::NodeId;

/// A located refusal attributed to the model form that produced it.
pub struct StateModelRefusal {
    /// The original static question's typed cause, retaining its raw vocabulary.
    pub cause: CheckCause,
    /// An absent dereferenced model field is classified as a missing name;
    /// other unknown model members are typing mismatches.
    pub absent_dereferenced_model_field: bool,
    /// For a call that found no dispatch operation: the receiver's static
    /// type, which the missing operation's family is looked up by (FR-302).
    pub receiver: Option<filament_exact::EffectiveId>,
}

impl StateModelRefusal {
    /// The owning semantic family, independent of the enclosing body.
    pub const fn family(&self) -> FamilyKind {
        FamilyKind::StateModel
    }

    /// The one decision table of this refusal: the code and cause tag it
    /// decides itself, or `None` to take the wrapped cause's own.
    fn decided(&self) -> Option<(fsl_foundation::diagnostic::Code, &'static str)> {
        use fsl_foundation::diagnostic::Code;
        match (&self.cause, self.absent_dereferenced_model_field) {
            (CheckCause::UnknownField { .. }, true) => {
                Some((Code::MissingDeclaration, "missing-name"))
            }
            (CheckCause::UnknownField { .. }, false) => Some((Code::IllTyped, "type-mismatch")),
            _ => None,
        }
    }

    /// The diagnostic code for the wrapped cause and its owning model field.
    #[implements("FR-363-AC-2", "FR-363-AC-5", "FR-363-AC-9")]
    pub fn code(&self) -> fsl_foundation::diagnostic::Code {
        self.decided()
            .map_or_else(|| self.cause.code(), |(code, _)| code)
    }

    /// One hand-over of [`CheckCause::code`]: the wrapped cause, or the code
    /// this refusal decides itself.
    pub(super) fn code_step(&self) -> super::refusal::Step<'_, fsl_foundation::diagnostic::Code> {
        use super::refusal::Step;
        match self.decided() {
            Some((code, _)) => Step::Done(code),
            None => Step::Next(&self.cause),
        }
    }

    /// One hand-over of [`CheckCause::cause`].
    pub(super) fn cause_step(&self) -> super::refusal::TagStep<'_> {
        use super::refusal::TagStep;
        match self.decided() {
            Some((_, tag)) => TagStep::Done(Some(tag)),
            None => TagStep::Next(&self.cause),
        }
    }

    /// The diagnostic cause tag, when this refusal has one.
    #[implements("FR-363-AC-2", "FR-363-AC-5", "FR-363-AC-9")]
    pub fn cause_tag(&self) -> Option<&'static str> {
        self.decided()
            .map_or_else(|| self.cause.cause(), |(_, tag)| Some(tag))
    }

    /// The published code and cause, attributed only when rendered.
    #[implements("FR-363-AC-2", "FR-363-AC-5", "FR-363-AC-9")]
    pub fn catalog_code(&self) -> Option<CatalogCode> {
        let code = self.code();
        let cause = self.cause_tag()?;
        Some(
            CatalogCode::new(code.as_str(), cause).with_prefix(self.family().catalog_code_prefix()),
        )
    }
}

/// One static question about a model form. Operands are already typed and
/// stored in the enclosing typer's arena; this hook never traverses syntax.
pub(crate) enum Form {
    Target(TypeForm),
    Attribute {
        reference: NodeId,
        value_type: ValueType,
        field: String,
        member_span: Option<fsl_foundation::Span>,
        operand_location: Location,
        derefed: bool,
        /// Whether a bare `r.f` over a reference reads a field here: in a
        /// state clause (FR-104), or after an explicit `deref(...)`.
        field_reads: bool,
    },
    Reaches {
        source: NodeId,
        source_type: ValueType,
        target: NodeId,
        target_type: ValueType,
        edge: String,
    },
    ReachesContext(bool),
    AllInstances {
        target: ValueType,
        population: NodeId,
        population_type: ValueType,
        operand_location: Location,
    },
    Population {
        value_type: ValueType,
    },
    Lookup {
        target: ValueType,
        population: NodeId,
        reference: NodeId,
        reference_type: ValueType,
        reference_location: Location,
        absence: AbsenceMode,
    },
    DispatchContext(ClauseKind),
    DispatchOperation {
        receiver_type: ValueType,
        member: String,
        arity: usize,
    },
    Dispatch {
        receiver: NodeId,
        operation: usize,
        arguments: Vec<NodeId>,
    },
    Argument {
        actual: ValueType,
        required: ValueType,
    },
}

pub(crate) struct Request {
    pub(crate) form: Form,
    pub(crate) location: Location,
}

#[allow(clippy::large_enum_variant)] // a boxed ValueType would bypass the storage budget
pub(crate) enum Checked {
    Node(Box<NodeDraft>),
    Type(ValueType),
    Operation(usize),
    Admitted,
}

/// The refusal of a use of the member `untyped`, which has no checked type.
fn untyped_cause(untyped: &super::check::UntypedMember) -> CheckCause {
    CheckCause::UntypedMember(Box::new(super::refusal::UntypedMemberRefusal {
        owner: untyped.owner_name.clone(),
        member: untyped.name.clone(),
        locus: untyped.locus.clone(),
    }))
}

/// FR-363: the `Navigate` node `r.name` over `end` checks to, and its static
/// type, which the destination end's multiplicity gives. The direction is
/// decided before the multiplicity.
pub(super) fn navigation(
    end: &Navigable<'_>,
    reference: NodeId,
    exact: Exact<'_>,
) -> Result<(NodeKind<NodeId>, ValueType), CheckCause> {
    let (bounds, storage) = (exact.bounds(), exact.storage());
    if !end.direction_admitted() {
        return Err(CheckCause::IllTyped(IllTypedCause::OperatorIneligible));
    }
    let destination = end.destination();
    let multiplicity = destination
        .multiplicity
        .ok_or(CheckCause::IllTyped(IllTypedCause::OperatorIneligible))?;
    let element = ValueType::Reference(destination.object.clone());
    let value_type = match (multiplicity.lower, multiplicity.upper) {
        (0, Some(1)) => ValueType::option(element, bounds, storage).map_err(CheckCause::Stopped)?,
        (1, Some(1)) => element,
        (lower, upper) => {
            let bound = upper
                .map(|upper| CardinalityBound::new(lower, upper))
                .transpose()
                .map_err(|_| CheckCause::UnrepresentableBound)?;
            let kind = match (multiplicity.ordered, multiplicity.unique) {
                (false, false) => CollectionKind::Bag,
                (false, true) => CollectionKind::Set,
                (true, false) => CollectionKind::Sequence,
                (true, true) => CollectionKind::OrderedSet,
            };
            ValueType::collection(CollectionType::new(kind, element, bound), bounds, storage)
                .map_err(CheckCause::Stopped)?
        }
    };
    let kind = NodeKind::Navigate {
        reference,
        relationship: end.relationship.key.clone(),
        role: end.role.to_owned(),
        near: end.near,
        unique: multiplicity.unique,
    };
    Ok((kind, value_type))
}

type AttributeCandidates<'a> = (
    Option<filament_semantic_value::declaration::EffectiveAttribute<'a>>,
    Vec<Navigable<'a>>,
);

pub(super) fn attribute_candidates<'a>(
    scope: &'a Scope,
    object: &filament_exact::EffectiveId,
    member: &str,
    derefed: bool,
    exact: Exact<'_>,
    mut fund: impl FnMut(usize) -> bool,
) -> Result<Option<AttributeCandidates<'a>>, Stop> {
    let attributes = scope.types().attributes(object.clone());
    let mut field = None;
    for attribute in attributes.iter().flat_map(|attributes| attributes.iter()) {
        if !fund(0) {
            return Ok(None);
        }
        if attribute.field().name() == member {
            field = Some(attribute);
            break;
        }
    }
    // An explicit dereference names the object, which has no relationship ends.
    let ends = if derefed {
        Vec::new()
    } else {
        scope
            .relationships()
            .navigable_while(scope.types(), object.clone(), member, exact, || {
                fund(std::mem::size_of::<Navigable<'_>>())
            })?
    };
    Ok(fund(0).then_some((field, ends)))
}

pub(super) enum DispatchLookup<'a> {
    Untyped(&'a super::check::UntypedMember),
    Missing,
    WrongArity,
    Selected(
        usize,
        &'a filament_checked::model::dispatch::DispatchOperation,
    ),
}

pub(super) fn dispatch_lookup<'a>(
    scope: &'a Scope,
    receiver: &filament_exact::EffectiveId,
    member: &str,
    arity: usize,
    before: impl FnMut() -> bool,
) -> DispatchLookup<'a> {
    dispatch_lookup_in(
        scope,
        scope.dispatch_operations().iter(),
        receiver,
        member,
        arity,
        before,
    )
}

pub(super) fn dispatch_lookup_in<'a>(
    scope: &'a Scope,
    operations: impl Iterator<Item = &'a filament_checked::model::dispatch::DispatchOperation>,
    receiver: &filament_exact::EffectiveId,
    member: &str,
    arity: usize,
    mut before: impl FnMut() -> bool,
) -> DispatchLookup<'a> {
    if let Some(untyped) =
        scope.untyped_member_while(receiver, member, UntypedKind::Operation, &mut before)
    {
        return DispatchLookup::Untyped(untyped);
    }
    let Some((index, operation)) = operations
        .enumerate()
        .take_while(|_| before())
        .find(|(_, operation)| &operation.receiver_type == receiver && operation.member == member)
    else {
        return DispatchLookup::Missing;
    };
    if !(operation.required_arity..=operation.parameters.len()).contains(&arity) {
        return DispatchLookup::WrongArity;
    }
    DispatchLookup::Selected(index, operation)
}

/// Every field and relationship end a name matched, field first (FR-363,
/// FR-365).
fn member_candidates(
    declared: Option<filament_semantic_value::declaration::EffectiveAttribute<'_>>,
    ends: &[Navigable<'_>],
) -> Vec<MemberCandidate> {
    declared
        .map(|attribute| MemberCandidate::Field(attribute.identity()))
        .into_iter()
        .chain(ends.iter().map(|end| MemberCandidate::RelationshipEnd {
            relationship: end.relationship.key.clone(),
            side: end.near,
        }))
        .collect()
}

/// FR-365 "Checking" 2 to 5 for `reaches(a, b, name)` over `end`: the second
/// operand's object type `other` conforms to the near end's type (the first
/// operand's does by the end's resolution), then direction and destination
/// type. Destination multiplicity does not affect reachability.
fn reaches_end(
    end: &Navigable<'_>,
    types: &filament_semantic_value::declaration::TypeEnvironment,
    other: &filament_exact::EffectiveId,
    exact: Exact<'_>,
) -> Result<(), CheckCause> {
    let ineligible = || CheckCause::IllTyped(IllTypedCause::OperatorIneligible);
    let near = &end.relationship.end(end.near).object;
    if !types
        .conforms(other, near, exact.bounds(), exact.storage())
        .map_err(CheckCause::Stopped)?
    {
        return Err(ineligible());
    }
    if !end.direction_admitted() {
        return Err(ineligible());
    }
    let destination = end.destination();
    if &destination.object != near {
        return Err(ineligible());
    }
    Ok(())
}

/// The sole StateModel S3 family hook. StateModel has no S6a entry.
pub(crate) struct StateModelFamily;

impl FamilyContract for StateModelFamily {
    type Form = Request;
    type Checked = Checked;
    type Cause = SemanticCheckRefusal;
    type Declarations<'a> = Scope;
    type Claim = ();

    #[deny(clippy::wildcard_enum_match_arm)]
    #[implements("FR-363-AC-2", "FR-363-AC-5", "FR-363-AC-9")]
    fn check<'a>(
        request: &Request,
        cx: &mut CheckContext<'a, Scope>,
    ) -> CheckOutcome<Checked, SemanticCheckRefusal> {
        let scope = cx.declarations();
        let source_owner = cx.source_owner().cloned();
        let location = &request.location;
        let refuse = |at: &Location, cause| SemanticCheckRefusal {
            location: at.clone(),
            cause: Box::new(CheckCause::StateModel(Edge::new(StateModelRefusal {
                cause,
                absent_dereferenced_model_field: false,
                receiver: None,
            }))),
        };
        let refuse_absent_dereferenced_model_field = |at: &Location, cause| SemanticCheckRefusal {
            location: at.clone(),
            cause: Box::new(CheckCause::StateModel(Edge::new(StateModelRefusal {
                cause,
                absent_dereferenced_model_field: true,
                receiver: None,
            }))),
        };
        let mismatch =
            |at: &Location| refuse(at, CheckCause::IllTyped(IllTypedCause::TypeMismatch));
        let ineligible =
            |at: &Location| refuse(at, CheckCause::IllTyped(IllTypedCause::OperatorIneligible));
        let missing = |name: &str| refuse(location, CheckCause::MissingName(name.to_owned()));
        let exact = Exact::new(cx.exec.bounds(), cx.exec.storage());
        let (bounds, storage) = (exact.bounds(), exact.storage());
        let stopped = |stop: Stop| super::stage_exec::stop_refusal(location, &stop);
        let copy = |value_type: &ValueType| value_type.checked_copy(bounds, storage).map_err(stopped);
        let make = |kind, value_type| {
            Checked::Node(Box::new(NodeDraft {
                kind,
                value_type,
                location: location.clone(),
                equality_producer: None,
                field_population: None,
                equality_range_context: None,
                type_argument: None,
                binder_annotation: None,
            }))
        };
        let checked = (|| -> Result<Checked, SemanticCheckRefusal> {
            Ok(match &request.form {
                Form::Target(form) => {
                    let value_type = super::type_form::resolve_type_form(
                        &scope.in_source(source_owner.as_ref(), exact),
                        form,
                        location,
                    )
                    .map_err(|error| refuse(&error.location, *error.cause))?;
                    if !matches!(value_type, ValueType::Reference(_)) {
                        return Err(mismatch(location));
                    }
                    Checked::Type(value_type)
                }
                Form::Attribute {
                    reference,
                    value_type,
                    field,
                    member_span,
                    operand_location,
                    derefed,
                    field_reads,
                } => {
                    let ValueType::Reference(object) = value_type else {
                        return Err(mismatch(operand_location));
                    };
                    let Some((declared, ends)) =
                        attribute_candidates(scope, object, field, *derefed, exact, |_| true)
                            .map_err(stopped)?
                    else {
                        return Err(fault(location));
                    };
                    match (declared, ends.as_slice()) {
                        (None, []) if scope.history_names.contains(field) => {
                            // FR-138: a history field is the refinement's own.
                            return Err(refuse(location, CheckCause::MissingName(field.clone())));
                        }
                        (None, []) => {
                            // FR-056-AC-43: a field declared with no checked
                            // type is refused where it is used. Preserve owner,
                            // spelling and token span for an absent model field;
                            // StateModel catalog attribution classifies it as a
                            // missing declaration (FR-363-AC-9).
                            if let Some(untyped) =
                                scope.untyped_member(object, field, UntypedKind::Field)
                            {
                                return Err(refuse(location, untyped_cause(untyped)));
                            }
                            let owner = scope
                                .object_type_name(source_owner.as_ref(), object)
                                .ok_or_else(|| fault(location))?;
                            let unknown_field = CheckCause::UnknownField {
                                owner: owner.into(),
                                field: field.as_str().into(),
                                span: *member_span,
                            };
                            if *derefed
                                && !scope.relationships().declares_role_for(
                                    scope.types(),
                                    object.clone(),
                                    field,
                                    exact,
                                )
                                .map_err(stopped)?
                            {
                                return Err(refuse_absent_dereferenced_model_field(
                                    location,
                                    unknown_field,
                                ));
                            }
                            return Err(refuse(location, unknown_field));
                        }
                        (Some(_), []) if !*field_reads => return Err(mismatch(location)),
                        (Some(attribute), []) => {
                            let declared = attribute.field();
                            let optional = declared.presence() == Presence::Optional;
                            let value_type = copy(declared.value_type())?;
                            let value_type = if optional {
                                ValueType::option(value_type, bounds, storage).map_err(stopped)?
                            } else {
                                value_type
                            };
                            make(
                                NodeKind::Attribute {
                                    reference: *reference,
                                    field: attribute.identity(),
                                    optional,
                                    derefed: *derefed,
                                },
                                value_type,
                            )
                        }
                        (None, [end]) => {
                            let (kind, value_type) = navigation(end, *reference, exact)
                                .map_err(|cause| refuse(location, cause))?;
                            make(kind, value_type)
                        }
                        (declared, ends) => {
                            let candidates = member_candidates(declared, ends);
                            return Err(refuse(
                                location,
                                CheckCause::AmbiguousMember(Box::new(AmbiguousMember {
                                    name: field.clone(),
                                    candidates,
                                })),
                            ));
                        }
                    }
                }
                Form::Reaches {
                    source,
                    source_type,
                    target,
                    target_type,
                    edge,
                } => {
                    let (ValueType::Reference(object), ValueType::Reference(other)) =
                        (source_type, target_type)
                    else {
                        return Err(ineligible(location));
                    };
                    let (edge_owner, member) = match edge.rsplit_once("::") {
                        Some((owner, member)) => {
                            let owner = scope
                                .object_type_named(source_owner.as_ref(), owner)
                                .ok_or_else(|| missing(edge))?;
                            (owner, member)
                        }
                        None => (object.clone(), edge.as_str()),
                    };
                    let declared = scope.types().attribute(edge_owner.clone(), member);
                    let ends: Vec<Navigable<'_>> = scope
                        .relationships()
                        .navigable(scope.types(), edge_owner.clone(), member, exact)
                        .map_err(stopped)?;
                    let conforms = !matches!((&declared, ends.as_slice()), (None, []))
                        && scope
                            .types()
                            .conforms(object, &edge_owner, bounds, storage)
                            .map_err(stopped)?;
                    let attribute = match (declared, ends.as_slice()) {
                        (None, []) => return Err(missing(edge)),
                        _ if !conforms => {
                            return Err(ineligible(location));
                        }
                        (Some(attribute), []) => attribute,
                        (None, [end]) => {
                            reaches_end(end, scope.types(), other, exact)
                                .map_err(|cause| refuse(location, cause))?;
                            return Ok(make(
                                NodeKind::ReachesEnd {
                                    source: *source,
                                    target: *target,
                                    relationship: end.relationship.key.clone(),
                                    role: end.role.to_owned(),
                                    near: end.near,
                                    population: None,
                                },
                                ValueType::Boolean,
                            ));
                        }
                        (declared, ends) => {
                            return Err(refuse(
                                location,
                                CheckCause::AmbiguousMember(Box::new(AmbiguousMember {
                                    name: edge.clone(),
                                    candidates: member_candidates(declared, ends),
                                })),
                            ));
                        }
                    };
                    let owner = attribute.owner();
                    let endpoints_admitted = if scope.complete_model {
                        scope
                            .types()
                            .conforms(object, &owner, bounds, storage)
                            .map_err(stopped)?
                            && scope
                                .types()
                                .conforms(other, &owner, bounds, storage)
                                .map_err(stopped)?
                    } else {
                        *object == owner && *other == owner
                    };
                    if !endpoints_admitted {
                        return Err(ineligible(location));
                    }
                    let declared = attribute.field();
                    let names_object = |ty: &ValueType| ty == &ValueType::Reference(owner);
                    let admitted = match (declared.presence(), declared.value_type()) {
                        (_, ValueType::Reference(_)) => names_object(declared.value_type()),
                        (Presence::Required, ValueType::Collection(collection)) => {
                            collection.kind() == CollectionKind::Sequence
                                && names_object(collection.element())
                        }
                        _ => false,
                    };
                    if !admitted {
                        return Err(ineligible(location));
                    }
                    make(
                        NodeKind::Reaches {
                            source: *source,
                            target: *target,
                            edge: attribute.identity(),
                        },
                        ValueType::Boolean,
                    )
                }
                Form::ReachesContext(in_state_clause) => {
                    if !in_state_clause {
                        return Err(ineligible(location));
                    }
                    Checked::Admitted
                }
                Form::AllInstances {
                    target,
                    population,
                    population_type,
                    operand_location,
                } => {
                    let ValueType::Population(maximum) = population_type else {
                        return Err(ineligible(operand_location));
                    };
                    let bound = maximum
                        .map(|maximum| {
                            CardinalityBound::new(0, maximum)
                                .map_err(|_| refuse(location, CheckCause::UnrepresentableBound))
                        })
                        .transpose()?;
                    make(
                        NodeKind::AllInstances {
                            population: *population,
                        },
                        ValueType::collection(
                            CollectionType::new(CollectionKind::Set, copy(target)?, bound),
                            bounds,
                            storage,
                        )
                        .map_err(stopped)?,
                    )
                }
                Form::Population { value_type } => {
                    if !matches!(value_type, ValueType::Population(_)) {
                        return Err(ineligible(location));
                    }
                    Checked::Admitted
                }
                Form::Lookup {
                    target,
                    population,
                    reference,
                    reference_type,
                    reference_location,
                    absence,
                } => {
                    let (ValueType::Reference(s), ValueType::Reference(t)) =
                        (reference_type, target)
                    else {
                        return Err(mismatch(reference_location));
                    };
                    if !scope
                        .types()
                        .conforms(s, t, bounds, storage)
                        .map_err(stopped)?
                    {
                        return Err(mismatch(reference_location));
                    }
                    let value_type = match absence {
                        AbsenceMode::Undefined | AbsenceMode::Refused => copy(target)?,
                        AbsenceMode::Empty => {
                            ValueType::option(copy(target)?, bounds, storage).map_err(stopped)?
                        }
                    };
                    make(
                        NodeKind::Lookup {
                            population: *population,
                            reference: *reference,
                            absence: *absence,
                        },
                        value_type,
                    )
                }
                Form::DispatchContext(kind) => {
                    if !matches!(
                        kind,
                        ClauseKind::Invariant
                            | ClauseKind::Precondition
                            | ClauseKind::Postcondition
                    ) {
                        return Err(ineligible(location));
                    }
                    Checked::Admitted
                }
                Form::DispatchOperation {
                    receiver_type,
                    member,
                    arity,
                } => {
                    let ValueType::Reference(receiver_type) = receiver_type else {
                        return Err(ineligible(location));
                    };
                    // FR-056-AC-43: an operation with a parameter or result of
                    // no checked type is refused at the call.
                    match dispatch_lookup(scope, receiver_type, member, *arity, || true) {
                        DispatchLookup::Untyped(untyped) => {
                            return Err(refuse(location, untyped_cause(untyped)))
                        }
                        DispatchLookup::Missing => {
                            let mut refusal = missing(member);
                            if let CheckCause::StateModel(model) = refusal.cause.as_mut() {
                                model.receiver = Some(receiver_type.clone());
                            }
                            return Err(refusal);
                        }
                        DispatchLookup::WrongArity => return Err(mismatch(location)),
                        DispatchLookup::Selected(index, _) => Checked::Operation(index),
                    }
                }
                Form::Dispatch {
                    receiver,
                    operation,
                    arguments,
                } => {
                    let operation_decl = scope
                        .dispatch_operations()
                        .get(*operation)
                        .ok_or_else(|| fault(location))?;
                    make(
                        NodeKind::Dispatch {
                            receiver: *receiver,
                            table: operation_decl.table,
                            operation: *operation,
                            arguments: arguments.clone(),
                        },
                        copy(&operation_decl.result)?,
                    )
                }
                Form::Argument { actual, required } => {
                    // A reference upcast, or (FR-359 item 6) a record whose most-specific type conforms to the parameter's record type.
                    let admitted = actual == required
                        || match (actual, required) {
                            (ValueType::Reference(s), ValueType::Reference(t)) => scope
                                .types()
                                .conforms(s, t, bounds, storage)
                                .map_err(stopped)?,
                            (ValueType::Composite(s), ValueType::Composite(t)) => scope
                                .types()
                                .composite_conforms(s, t, bounds, storage)
                                .map_err(stopped)?,
                            _ => false,
                        };
                    if !admitted {
                        return Err(mismatch(location));
                    }
                    Checked::Type(copy(required)?)
                }
            })
        })()
        .map_err(StageFailure::Refused)?;
        cx.diagnostics.record(
            cx.scopes,
            format!(
                "state-model: checked form (node limit={})",
                cx.limits().node_count,
            ),
        );
        Ok(Staged::new(checked))
    }

    fn requirements(_checked: &Checked) -> Vec<()> {
        Vec::new()
    }
}

/// The state-model checker lost a checked result shape.
pub(crate) fn fault(location: &Location) -> SemanticCheckRefusal {
    semantic_stage(location, "state-model-check-result-shape")
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod tests {
    use super::*;
    use crate::check::family::fixtures::{empty_scope, root_location};
    use crate::family::{DiagnosticSink, FamilyContractStageLimits, ScopeStack};
    use filament_checked::model::dispatch::DispatchOperation;
    use crate::check::test_exact::{collection_of, copied, node_key_of, option_of, type_environment};
    use ix_trace_rs::trace;

    fn check_dispatch_arity(arity: usize) -> Result<Checked, SemanticCheckRefusal> {
        let mut scope = empty_scope();
        let receiver = crate::check::test_exact::effective_id(None, "acme", "ix://acme/Order");
        scope.dispatch_operations.push(DispatchOperation {
            receiver_type: receiver.clone(),
            member: "note".to_owned(),
            parameters: vec![ValueType::Integer, option_of(ValueType::Integer)],
            required_arity: 1,
            result: ValueType::Boolean,
            selected_operation_owner: receiver.clone(),
            selected_operation: "note".to_owned(),
            table: 0,
        });
        let mut exec = crate::check::stage_exec::StageExec::roomy();
        let mut diagnostics = DiagnosticSink::default();
        let mut scopes = ScopeStack::default();
        let mut context = CheckContext::new(
            &scope,
            FamilyContractStageLimits {
                input_bytes: 123,
                node_count: 37,
            },
            &mut exec,
            &mut diagnostics,
            &mut scopes,
        );
        StateModelFamily::check(
            &Request {
                form: Form::DispatchOperation {
                    receiver_type: ValueType::Reference(receiver),
                    member: "note".to_owned(),
                    arity,
                },
                location: root_location(),
            },
            &mut context,
        )
        .map(|checked| checked.into_value())
        .map_err(|failure| match failure {
            fsl_foundation::diagnostic::StageFailure::Refused(refusal) => refusal,
            failure => panic!("dispatch arity check stopped unexpectedly: {failure:?}"),
        })
    }

    #[trace("FR-103-AC-12", "FSpec-FR-151-AC-20")]
    #[test]
    fn dispatch_calls_may_omit_only_a_trailing_optional_parameter() {
        assert!(matches!(check_dispatch_arity(1), Ok(Checked::Operation(0))));
        assert!(matches!(check_dispatch_arity(2), Ok(Checked::Operation(0))));
        for arity in [0, 3] {
            let Err(refusal) = check_dispatch_arity(arity) else {
                panic!("invalid arity {arity} must be refused");
            };
            assert!(
                matches!(
                    refusal.cause.as_ref(),
                    CheckCause::StateModel(model)
                        if matches!(
                            &model.cause,
                            CheckCause::IllTyped(IllTypedCause::TypeMismatch)
                        )
                ),
                "arity {arity} was refused as {:?}",
                refusal.cause
            );
        }
    }

    #[trace("FR-300-AC-1")]
    #[test]
    fn nested_model_hook_uses_the_enclosing_exec_sink_limits_and_scope() {
        let scope = empty_scope();
        let mut exec = crate::check::stage_exec::StageExec::roomy();
        let mut diagnostics = DiagnosticSink::default();
        let mut scopes = ScopeStack::default();
        scopes.enter("enclosing");
        diagnostics.record(&scopes, "existing diagnostic");
        let mut enclosing = CheckContext::new(
            &(),
            FamilyContractStageLimits {
                input_bytes: 123,
                node_count: 37,
            },
            &mut exec,
            &mut diagnostics,
            &mut scopes,
        );
        {
            let mut nested = enclosing.reborrow(&scope);
            assert_eq!(nested.limits().input_bytes, 123);
            let result = StateModelFamily::check(
                &Request {
                    form: Form::Population {
                        value_type: ValueType::Population(Some(3)),
                    },
                    location: root_location(),
                },
                &mut nested,
            )
            .unwrap()
            .into_value();
            assert!(matches!(result, Checked::Admitted));
        }
        let entries = diagnostics.entries();
        assert_eq!(entries.len(), 2);
        assert_eq!(entries[0].message, "existing diagnostic");
        assert_eq!(entries[1].scope, "enclosing");
        assert!(entries[1].message.contains("node limit=37"));
        assert_eq!(scopes.path(), "enclosing");
    }

    /// FR-359-AC-8 (TC-1001): a model-operation argument whose record type
    /// conforms to the parameter's record type is admitted and keeps the
    /// parameter's declared type; a parent at a child-typed parameter, an
    /// unrelated record, and a collection of the child at a collection of the
    /// parent are refused `ill_typed`/`type-mismatch`.
    #[trace("FR-359-AC-8", "TC-1001")]
    #[test]
    fn a_dispatch_argument_admits_a_conforming_record_only() {
        use filament_exact::{CollectionKind, CollectionType, NodeKey, Presence};
        use filament_semantic_value::declaration::{
            CompositeDeclaration, CompositeShape, FieldDeclaration,
        };
        let [money, taxed, fee] = [1, 2, 3].map(|byte| {
            node_key_of(
                "fixture",
                vec![filament_exact::PathSegment::Text(format!("n{byte}"))],
                0,
            )
            .expect("a fixture key")
        });
        let record = |key, name: &str, supertypes: Vec<NodeKey>| {
            CompositeDeclaration::new(
                key,
                name,
                CompositeShape::Record(vec![FieldDeclaration::new(
                    "amount",
                    ValueType::Integer,
                    Presence::Required,
                )]),
            )
            .with_supertypes(supertypes)
        };
        let types = type_environment(
            [
                record(money.clone(), "Money", vec![]),
                record(taxed.clone(), "TaxedMoney", vec![money.clone()]),
                record(fee.clone(), "Fee", vec![]),
            ],
            [],
        );
        let scope = crate::check::family::fixtures::scope_with(types, Vec::new());
        let mut exec = crate::check::stage_exec::StageExec::roomy();
        let mut diagnostics = DiagnosticSink::default();
        let mut scopes = ScopeStack::default();
        let mut enclosing = CheckContext::new(
            &(),
            FamilyContractStageLimits {
                input_bytes: 123,
                node_count: 37,
            },
            &mut exec,
            &mut diagnostics,
            &mut scopes,
        );
        let mut argument = |actual: ValueType, required: ValueType| {
            let mut nested = enclosing.reborrow(&scope);
            StateModelFamily::check(
                &Request {
                    form: Form::Argument { actual, required },
                    location: root_location(),
                },
                &mut nested,
            )
            .map(|staged| staged.into_value())
        };
        let composite = ValueType::Composite;
        let sequence_of = |element| {
            collection_of(CollectionType::new(CollectionKind::Sequence, element, None))
        };
        for (actual, required) in [
            (composite(taxed.clone()), composite(money.clone())),
            (composite(money.clone()), composite(money.clone())),
        ] {
            match argument(actual, copied(&required)) {
                Ok(Checked::Type(declared)) => assert_eq!(declared, required),
                other => panic!("admitted at the parameter's type, not {:?}", other.is_ok()),
            }
        }
        for (actual, required) in [
            (composite(money.clone()), composite(taxed.clone())),
            (composite(fee.clone()), composite(money.clone())),
            (
                sequence_of(composite(taxed.clone())),
                sequence_of(composite(money.clone())),
            ),
        ] {
            let refusal = argument(actual, required);
            assert!(
                matches!(
                    refusal,
                    Err(StageFailure::Refused(_))
                        | Err(StageFailure::RefusedWithPayload(_, _))
                ),
                "the parameter mismatch is a semantic refusal, not a stop: {refusal:?}"
            );
        }
    }
}
