// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-106 check 11: the frame and delta check.
//!
//! The decision itself is [`crate::model::population::decide_frame`], the
//! one frame decision `enforce_frame` (and so `admit_invocation`) also
//! runs. This module only builds its per-object input from the admitted
//! wire documents -- each object's most-specific type and each declared
//! field's [`DeclarationKey`] with its wire value -- once per population,
//! in FR-106's population order, and maps the decision's first finding.
//! Inside a clause run ([`enforce`]) every finding is an admission refusal.
//! In a `Frame` run ([`verdict`], FR-115) a change outside the frame is a
//! violation carrying the evaluated frame witness, and only a finding that
//! leaves the frame unevaluable (a declared delta that disagrees) is a
//! refusal.

use super::AdmissionRecordExt;
use ix_trace_rs::implements;
use std::collections::BTreeMap;

use filament_exact::{Bounds, EffectiveId, ObjectReference, Stop, StorageBudget, ValueType};

use super::document::{
    find_declaration, raw_field, read_context, record_declarations, record_field_type, RawObject,
    RawPopulation, SnapshotDocument,
};
use super::helpers::object_reference;
use super::relationships::{first_link_change, LinkFinding, RawEntry};
use super::{
    fault, refuse, view_of, AdmissionFailure, AdmissionRecord, DocumentRef, FrameChange,
    FrameVerdict, FrameWitness, LinkDifference, ModelView, PopulationKey, RawForm, SelectedObject,
    SnapshotValue,
};
use crate::model::accounting::{
    ModelNormalizationLimits, NormalizationStage, NormalizationSteps, NormalizationVisitFailure,
    StepVisit,
};
use crate::model::normalize::{ModelRefusal, ModelRefusalCause};
use crate::model::population::{
    decide_frame, FrameDecision, FrameObject, FrameStop as DecisionStop, FrameVisit,
};
use filament_checked::key::DeclarationKey;
use filament_checked::model::domain_package::OperationEffect;
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::declaration::TypeEnvironment;
use fsl_foundation::diagnostic::Code;

/// What check 11 reads besides the documents: the re-derived model views,
/// the checked type environment, and the operation's frame.
pub(super) struct FrameContext<'a> {
    /// Every re-derived model view.
    pub(super) views: &'a [ModelView],
    /// The checked package's type environment.
    pub(super) types: &'a TypeEnvironment,
    /// The view the clause's context type and operation resolve in.
    pub(super) context_view: &'a ModelView,
    /// The model limits: the conformance walk's `ancestor_steps` ceiling and
    /// the `steps` the frame's own charges are counted against.
    pub(super) limits: ModelNormalizationLimits,
    /// The operation's authored frame.
    pub(super) effect: &'a OperationEffect,
    /// The caller's value bounds.
    pub(super) bounds: &'a Bounds,
    /// The caller's storage owner.
    pub(super) storage: &'a StorageBudget,
}

/// Who the invocation's receiver and reference arguments are (FR-013): what
/// the frame's receiver-scoped and argument-scoped entries ground in.
pub(super) struct FrameBinding<'a> {
    /// The invocation's `self`: none for an operation of a state machine,
    /// whose receiver is its context.
    pub(super) receiver: Option<&'a SelectedObject>,
    /// Each reference parameter's bound object, by parameter name.
    pub(super) arguments: Vec<(String, &'a SelectedObject)>,
}

impl FrameBinding<'_> {
    /// The receiver's identity when it is in population `name`.
    fn receiver_in(&self, name: &str) -> Option<&str> {
        self.receiver
            .filter(|receiver| receiver.population.as_str() == name)
            .map(|receiver| receiver.key.as_str())
    }

    /// `(parameter, object)` for each argument bound to an object of
    /// population `name`.
    fn arguments_in(&self, name: &str) -> Vec<(String, String)> {
        self.arguments
            .iter()
            .filter(|(_, object)| object.population.as_str() == name)
            .map(|(parameter, object)| (parameter.clone(), object.key.clone()))
            .collect()
    }
}

/// One snapshot of the invocation as check 11 reads it: its populations and
/// the relationship entries it lists.
#[derive(Clone, Copy)]
pub(super) struct FrameSnapshot<'a> {
    /// The snapshot's populations, in document order.
    pub(super) populations: &'a [RawPopulation],
    /// The snapshot's `relationships` entries, in document order.
    pub(super) relationships: &'a [RawEntry],
}

/// What this module keeps about one wire object beside its
/// [`FrameObject`]: its effective type, to reference it once it is created
/// or deleted, and each declared field's wire name, to report a refusal.
struct WireFacts<'a> {
    effective_type: EffectiveId,
    names: BTreeMap<DeclarationKey, &'a str>,
}

/// One population's objects on one side, in document order:
/// `frame[i]` and `facts[i]` describe the same object.
struct WireSide<'a> {
    frame: Vec<FrameObject<'a, TypedRaw<'a>>>,
    facts: Vec<WireFacts<'a>>,
}

impl WireSide<'_> {
    fn facts_of(&self, object: &str) -> Option<&WireFacts<'_>> {
        self.frame
            .iter()
            .position(|frame| frame.object == object)
            .and_then(|at| self.facts.get(at))
    }
}

/// `object` as [`decide_frame`] reads it. Check 6 already admitted it, so
/// its type resolves and every declared field is present: a failure here is
/// a broken admission invariant, never a document defect.
fn wire_object<'a>(
    context: &FrameContext<'a>,
    object: &'a RawObject,
) -> Result<(FrameObject<'a, TypedRaw<'a>>, WireFacts<'a>), AdmissionFailure> {
    let (view, type_identity) = find_declaration(context.views, object.type_identity.as_str())
        .ok_or_else(|| fault("frame-object-type-unresolved"))?;
    let effective_type = view
        .view
        .type_identities()
        .get(&type_identity)
        .ok_or_else(|| fault("frame-object-type-has-no-effective-id"))?
        .clone();
    let (fields, names) = wire_fields(context, effective_type.clone(), &object.fields)?;
    Ok((
        FrameObject {
            object: object.key.as_str(),
            type_identity,
            fields,
        },
        WireFacts {
            effective_type,
            names,
        },
    ))
}

/// The typed field values of an instance of `effective_type` whose wire
/// values are `values`, keyed by each field's declaration, and each field's
/// wire name by the same key.
type WireFields<'a> = (
    BTreeMap<DeclarationKey, TypedRaw<'a>>,
    BTreeMap<DeclarationKey, &'a str>,
);

fn wire_fields<'a>(
    context: &FrameContext<'a>,
    effective_type: EffectiveId,
    values: &'a [(String, SnapshotValue)],
) -> Result<WireFields<'a>, AdmissionFailure> {
    let attributes = context
        .types
        .attributes(effective_type)
        .ok_or_else(|| fault("frame-object-type-has-no-checked-attributes"))?;
    let mut fields = BTreeMap::new();
    let mut names = BTreeMap::new();
    for attribute in attributes {
        let name = attribute.field().name();
        let owner = view_of(context.views, attribute.owner())
            .and_then(|owner_view| owner_view.declaration_key(attribute.owner()))
            .ok_or_else(|| fault("frame-field-owner-unresolved"))?;
        let key = DeclarationKey {
            package: owner.package.clone(),
            node: format!("{}/{name}", owner.node),
        };
        let Some(value) = raw_field(values, name) else {
            // An optional member admission let the object leave out has no
            // value to compare; it compares equal to an explicit `absent` and
            // to the same omission, and differs from a present value.
            if attribute.field().presence() == filament_exact::Presence::Optional {
                continue;
            }
            return Err(fault("frame-declared-field-missing"));
        };
        fields.insert(
            key.clone(),
            TypedRaw {
                value,
                declared: attribute.field().value_type(),
            },
        );
        names.insert(key, name);
    }
    Ok((fields, names))
}

/// Population `name`'s objects in `populations`, in document order; empty
/// when `populations` does not list `name`.
fn wire_side<'a>(
    context: &FrameContext<'a>,
    populations: &'a [RawPopulation],
    name: &str,
) -> Result<WireSide<'a>, AdmissionFailure> {
    let mut side = WireSide {
        frame: Vec::new(),
        facts: Vec::new(),
    };
    let objects = populations
        .iter()
        .filter(|population| population.population == name)
        .flat_map(|population| &population.objects);
    for object in objects {
        let (frame, facts) = wire_object(context, object)?;
        side.frame.push(frame);
        side.facts.push(facts);
    }
    Ok(side)
}

/// `refusal` (from [`decide_frame`]) as an admission record naming
/// `population`, and the object and field it names.
fn admission_record(
    refusal: &ModelRefusal,
    population: &str,
    pre: &WireSide<'_>,
) -> AdmissionRecord {
    let record = super::admission_record(refusal.code, refusal.cause.as_str())
        .with("population", population.to_owned());
    match &refusal.cause {
        ModelRefusalCause::FrameCreateOutsideGrant { object, .. }
        | ModelRefusalCause::FrameTypeChanged { object, .. }
        | ModelRefusalCause::FrameDeleteOutsideGrant { object, .. } => {
            record.with("object", object.clone())
        }
        ModelRefusalCause::FrameFieldWriteOutsideGrant { object, field } => record
            .with("object", object.clone())
            .with("field", field_name(pre, object, field).to_owned()),
        // The delta causes and a conformance-walk limit name no single
        // object or field: the record names the population alone.
        _ => record,
    }
}

/// `field`'s wire name on `object` in `pre`, or its declaration node when
/// `pre` does not list it.
fn field_name<'a>(pre: &'a WireSide<'_>, object: &str, field: &'a DeclarationKey) -> &'a str {
    pre.facts_of(object)
        .and_then(|facts| facts.names.get(field).copied())
        .unwrap_or(field.node.as_str())
}

/// Why [`decide_frame`] stopped before a decision: a denied frame charge,
/// or the kernel stop of a field comparison.
enum FrameDenial {
    StepVisit(fsl_foundation::stop_record::StopRecord),
    Stopped(Stop),
}

impl From<NormalizationVisitFailure> for FrameDenial {
    fn from(failure: NormalizationVisitFailure) -> Self {
        match failure {
            NormalizationVisitFailure::Limit(limit) => Self::StepVisit(limit),
            NormalizationVisitFailure::Stopped(stop) => Self::Stopped(stop),
        }
    }
}

/// Where check 11 stopped short of the admitted delta.
enum FrameStop<'a> {
    /// A wire object check 6 should already have admitted did not resolve,
    /// a delta object's key was not a valid object identity, or a kernel
    /// operation stopped under the caller's bounds.
    Admission(Box<AdmissionFailure>),
    /// [`decide_frame`]'s first finding.
    Decision(Box<Decision<'a>>),
    /// A `frame.write` or `frame.redefines-link` charge the meter denied.
    Denied(fsl_foundation::stop_record::StopRecord),
    /// Step 5's first changed relationship instance.
    Link(Box<LinkFinding>),
}

/// [`decide_frame`]'s first finding, in `population`, with the pre side it
/// was decided over (for the field's wire name).
struct Decision<'a> {
    refusal: ModelRefusal,
    population: &'a str,
    pre: WireSide<'a>,
}

impl From<AdmissionFailure> for FrameStop<'_> {
    fn from(failure: AdmissionFailure) -> Self {
        Self::Admission(Box::new(failure))
    }
}

/// The admitted `(created, deleted)` object references over the whole
/// invocation.
type AdmittedDelta = (Vec<ObjectReference>, Vec<ObjectReference>);

/// FR-106 check 11: run [`decide_frame`] once per population, in the pre
/// snapshot's population document order, then any population only in the
/// post snapshot, then any population only `declared_created`/
/// `declared_deleted` names (so 11.4 still checks it). A population missing
/// from one side is an empty document there. Stops at the first finding.
#[implements("FR-106-AC-40")]
fn run<'a>(
    context: &FrameContext<'a>,
    binding: &FrameBinding<'_>,
    pre: FrameSnapshot<'a>,
    post: FrameSnapshot<'a>,
    declared_created: &'a [SelectedObject],
    declared_deleted: &'a [SelectedObject],
) -> Result<AdmittedDelta, FrameStop<'a>> {
    let (pre_populations, post_populations) = (pre.populations, post.populations);
    let mut order: Vec<&str> = Vec::new();
    let names = pre_populations
        .iter()
        .chain(post_populations)
        .map(|population| population.population.as_str())
        .chain(
            declared_created
                .iter()
                .chain(declared_deleted)
                .map(|object| object.population.as_str()),
        );
    for name in names {
        if !order.contains(&name) {
            order.push(name);
        }
    }

    let keys_in = |declared: &[SelectedObject], name: &str| -> Vec<String> {
        declared
            .iter()
            .filter(|object| object.population.as_str() == name)
            .map(|object| object.key.clone())
            .collect()
    };

    let records = record_declarations(
        context.views,
        context.types,
        context.bounds,
        context.storage,
    )
    .map_err(|stop| FrameStop::Admission(Box::new(AdmissionFailure::Stopped(stop))))?;
    let mut meter =
        NormalizationSteps::new(context.limits).with_cancel(context.bounds.cancel().clone());
    let mut created = Vec::new();
    let mut deleted = Vec::new();
    for name in order {
        let pre = wire_side(context, pre_populations, name)?;
        let post = wire_side(context, post_populations, name)?;
        let population_created = keys_in(declared_created, name);
        let population_deleted = keys_in(declared_deleted, name);
        let arguments = binding.arguments_in(name);
        let frame = FrameDecision {
            index: context.context_view.view.model_index(),
            ancestor_steps: context.limits.ancestor_steps,
            effect: context.effect,
            declared_created: &population_created,
            declared_deleted: &population_deleted,
            receiver: binding.receiver_in(name),
            arguments: &arguments,
        };
        let delta = match decide_frame(
            &frame,
            &pre.frame,
            &post.frame,
            |_, left, right| {
                typed_values_equal(
                    left,
                    right,
                    &|identity, field| record_field_type(&records, identity, field),
                    context.bounds,
                    context.storage,
                )
                .map_err(FrameDenial::Stopped)
            },
            &mut |charge| {
                let point = match charge {
                    FrameVisit::Write => NormalizationStage::FrameWrite,
                    FrameVisit::RedefinesLink => NormalizationStage::FrameRedefinesLink,
                };
                meter
                    .visit(StepVisit::new(point))
                    .map_err(FrameDenial::from)
            },
        ) {
            Ok(delta) => delta,
            Err(DecisionStop::Refused(refusal)) => {
                return Err(FrameStop::Decision(Box::new(Decision {
                    refusal,
                    population: name,
                    pre,
                })))
            }
            Err(DecisionStop::Denied(FrameDenial::StepVisit(incomplete))) => {
                return Err(FrameStop::Denied(incomplete))
            }
            Err(DecisionStop::Denied(FrameDenial::Stopped(stop))) => {
                return Err(FrameStop::Admission(Box::new(AdmissionFailure::Stopped(
                    stop,
                ))))
            }
        };

        for (keys, side, into) in [
            (&delta.created, &post, &mut created),
            (&delta.deleted, &pre, &mut deleted),
        ] {
            for key in keys {
                let facts = side
                    .facts_of(key)
                    .ok_or_else(|| fault("frame-delta-object-unresolved"))?;
                into.push(object_reference(
                    context.views,
                    facts.effective_type.clone(),
                    key,
                    context.bounds,
                    context.storage,
                )?);
            }
        }
    }
    // Step 5, once, after every population: the relationship instances.
    if let Some(link) = first_link_change(
        context.views,
        context.types,
        (pre.populations, pre.relationships),
        (post.populations, post.relationships),
        context.effect,
        declared_deleted,
        context.bounds,
        context.storage,
    )? {
        return Err(FrameStop::Link(Box::new(link)));
    }
    Ok((created, deleted))
}

/// FR-106 check 11 inside a clause run: every finding is an admission
/// refusal, since there the invocation is only input to the clause under
/// test (FR-115 Description). Returns the admitted `(created, deleted)`.
pub(super) fn enforce(
    context: &FrameContext<'_>,
    binding: &FrameBinding<'_>,
    pre: FrameSnapshot<'_>,
    post: FrameSnapshot<'_>,
    declared_created: &[SelectedObject],
    declared_deleted: &[SelectedObject],
) -> Result<AdmittedDelta, AdmissionFailure> {
    run(
        context,
        binding,
        pre,
        post,
        declared_created,
        declared_deleted,
    )
    .map_err(|stop| match stop {
        FrameStop::Admission(failure) => *failure,
        FrameStop::Decision(decision) => refuse(admission_record(
            &decision.refusal,
            decision.population,
            &decision.pre,
        )),
        FrameStop::Denied(incomplete) => AdmissionFailure::Recorded(incomplete),
        FrameStop::Link(link) => refuse(
            super::admission_record(Code::FrameViolation, "unauthorized-change")
                .with("population", link.source.population.as_str())
                .with("relationship", link.relationship.node.clone())
                .with("source", link.source.key.clone())
                .with("target", link.target.key.clone())
                .with("difference", link_difference_name(link.difference)),
        ),
    })
}

/// FR-106 check 11.6: the pre and the post context of a state machine's
/// clause (the read contexts of check 9, of `machine` or a specialization of
/// it) compared field by field in the machine's exposed effective field
/// order, as admitted typed values under the equality of each field's
/// declared type, as an object's fields are. A retype refuses first, naming
/// both machines; a changed field the operation's frame does not grant in
/// `modifies` refuses naming the machine and the field. A context needs no
/// `creates` or `deletes` grant and has no entry in `created` or `deleted`.
#[implements("FR-106-AC-46")]
pub(super) fn enforce_contexts<'a>(
    context: &FrameContext<'a>,
    machine: EffectiveId,
    pre: &'a SnapshotDocument,
    post: &'a SnapshotDocument,
) -> Result<(), AdmissionFailure> {
    const RECEIVER: &str = "context";
    let side = |snapshot: &'a SnapshotDocument| -> Result<_, AdmissionFailure> {
        let (raw, effective) = read_context(
            context.views,
            context.types,
            snapshot,
            machine.clone(),
            context.bounds,
            context.storage,
        )?
        .ok_or_else(|| fault("frame-read-context-missing"))?;
        let type_identity = view_of(context.views, effective.clone())
            .and_then(|view| view.declaration_key(effective.clone()))
            .cloned()
            .ok_or_else(|| fault("frame-context-machine-unresolved"))?;
        let (fields, names) = wire_fields(context, effective, &raw.fields)?;
        Ok((
            raw,
            names,
            FrameObject {
                object: RECEIVER,
                type_identity,
                fields,
            },
        ))
    };
    let (pre_raw, pre_names, pre_object) = side(pre)?;
    let (_, _, post_object) = side(post)?;
    let records = record_declarations(
        context.views,
        context.types,
        context.bounds,
        context.storage,
    )?;
    let frame = FrameDecision {
        index: context.context_view.view.model_index(),
        ancestor_steps: context.limits.ancestor_steps,
        effect: context.effect,
        declared_created: &[],
        declared_deleted: &[],
        receiver: Some(RECEIVER),
        arguments: &[],
    };
    let mut meter =
        NormalizationSteps::new(context.limits).with_cancel(context.bounds.cancel().clone());
    match decide_frame(
        &frame,
        &[pre_object],
        &[post_object],
        |_, left, right| {
            typed_values_equal(
                left,
                right,
                &|identity, field| record_field_type(&records, identity, field),
                context.bounds,
                context.storage,
            )
            .map_err(FrameDenial::Stopped)
        },
        &mut |charge| {
            let point = match charge {
                FrameVisit::Write => NormalizationStage::FrameWrite,
                FrameVisit::RedefinesLink => NormalizationStage::FrameRedefinesLink,
            };
            meter
                .visit(StepVisit::new(point))
                .map_err(FrameDenial::from)
        },
    ) {
        Ok(_) => Ok(()),
        Err(DecisionStop::Denied(FrameDenial::StepVisit(incomplete))) => {
            Err(AdmissionFailure::Recorded(incomplete))
        }
        Err(DecisionStop::Denied(FrameDenial::Stopped(stop))) => {
            Err(AdmissionFailure::Stopped(stop))
        }
        Err(DecisionStop::Refused(refusal)) => {
            let record = super::admission_record(refusal.code, refusal.cause.as_str())
                .with("machine", pre_raw.machine.clone());
            Err(refuse(match &refusal.cause {
                ModelRefusalCause::FrameTypeChanged {
                    pre_type,
                    post_type,
                    ..
                } => record
                    .with("pre_machine", pre_type.node.clone())
                    .with("post_machine", post_type.node.clone()),
                ModelRefusalCause::FrameFieldWriteOutsideGrant { field, .. } => record.with(
                    "field",
                    pre_names
                        .get(field)
                        .copied()
                        .unwrap_or(field.node.as_str())
                        .to_owned(),
                ),
                _ => record,
            }))
        }
    }
}

fn link_difference_name(difference: LinkDifference) -> &'static str {
    match difference {
        LinkDifference::Added => "added",
        LinkDifference::Removed => "removed",
    }
}

/// The three documents a Frame run's witness names.
pub(super) struct WitnessDocuments<'a> {
    pub(super) invocation: &'a DocumentRef,
    pub(super) pre: &'a DocumentRef,
    pub(super) post: &'a DocumentRef,
}

/// FR-106 check 11 as the thing under test (FR-115): a change outside the
/// frame (steps 1 to 3) is [`FrameVerdict::Violation`] carrying the
/// evaluated frame witness; any other finding, a declared delta that
/// disagrees (step 4) among them, is [`FrameVerdict::Refused`], since the
/// frame cannot be evaluated over that input. A broken invariant is a
/// `Fault`; a kernel stop of the caller's bounds is `Stopped`.
pub(super) fn verdict(
    context: &FrameContext<'_>,
    binding: &FrameBinding<'_>,
    documents: &WitnessDocuments<'_>,
    pre: FrameSnapshot<'_>,
    post: FrameSnapshot<'_>,
    declared_created: &[SelectedObject],
    declared_deleted: &[SelectedObject],
) -> Result<FrameVerdict, AdmissionFailure> {
    let stop = match run(
        context,
        binding,
        pre,
        post,
        declared_created,
        declared_deleted,
    ) {
        Ok(_) => return Ok(FrameVerdict::Holds),
        Err(stop) => stop,
    };
    let decision = match stop {
        FrameStop::Admission(failure) => match *failure {
            AdmissionFailure::Refused(record) => return Ok(FrameVerdict::Refused(*record)),
            AdmissionFailure::Incomplete(_) => {
                return Err(AdmissionFailure::Fault(InternalFault::new(
                    "observation-admission",
                    "frame-check-incomplete",
                )))
            }
            AdmissionFailure::Recorded(record) => return Ok(FrameVerdict::Stopped(record)),
            failure @ (AdmissionFailure::Fault(_) | AdmissionFailure::Stopped(_)) => {
                return Err(failure)
            }
        },
        // The first denied charge ends the check with the caller's budget
        // record and no frame verdict.
        FrameStop::Denied(incomplete) => return Ok(FrameVerdict::Stopped(incomplete)),
        FrameStop::Link(link) => {
            let LinkFinding {
                relationship,
                difference,
                source,
                target,
            } = *link;
            return Ok(FrameVerdict::Violation(Box::new(FrameWitness {
                code: Code::FrameViolation,
                cause: "unauthorized-change",
                invocation: documents.invocation.clone(),
                pre: documents.pre.clone(),
                post: documents.post.clone(),
                population: source.population.clone(),
                change: FrameChange::Link {
                    relationship,
                    difference,
                    source,
                    target,
                    modifies: context
                        .effect
                        .modifies
                        .iter()
                        .chain(&context.effect.receiver_modifies)
                        .cloned()
                        .collect(),
                },
            })));
        }
        FrameStop::Decision(decision) => *decision,
    };
    let Decision {
        refusal,
        population,
        pre,
    } = decision;
    // Only `frame_violation` is a change outside the frame. Step 4's delta
    // disagreement and a conformance-walk limit found none, so nothing is
    // violated: the frame cannot be evaluated over this input.
    if refusal.code != Code::FrameViolation {
        return Ok(FrameVerdict::Refused(admission_record(
            &refusal, population, &pre,
        )));
    }
    let effect = context.effect;
    let change = match &refusal.cause {
        ModelRefusalCause::FrameFieldWriteOutsideGrant { object, field } => {
            FrameChange::FieldWrite {
                object: object.clone(),
                field: field_name(&pre, object, field).to_owned(),
                // Every `modifies` entry the write was checked against,
                // whichever its scope: the witness names the field grants,
                // and the receiver is named by the invocation it carries.
                modifies: effect
                    .modifies
                    .iter()
                    .chain(&effect.receiver_modifies)
                    .cloned()
                    .collect(),
            }
        }
        ModelRefusalCause::FrameCreateOutsideGrant { object, type_name } => FrameChange::Created {
            object: object.clone(),
            type_name: type_name.clone(),
            creates: effect.creates.clone(),
        },
        ModelRefusalCause::FrameDeleteOutsideGrant { object, type_name } => FrameChange::Deleted {
            object: object.clone(),
            type_name: type_name.clone(),
            deletes: effect.deletes.clone(),
        },
        ModelRefusalCause::FrameTypeChanged {
            object,
            pre_type,
            post_type,
        } => FrameChange::Retyped {
            object: object.clone(),
            pre_type: pre_type.clone(),
            post_type: post_type.clone(),
        },
        // `decide_frame` raises `frame_violation` with the four causes above
        // alone; any other is a broken invariant, never a verdict.
        _ => {
            return Err(AdmissionFailure::Fault(InternalFault::new(
                "observation-admission",
                "frame-violation-cause-has-no-witness",
            )))
        }
    };
    Ok(FrameVerdict::Violation(Box::new(FrameWitness {
        code: refusal.code,
        cause: refusal.cause.as_str(),
        invocation: documents.invocation.clone(),
        pre: documents.pre.clone(),
        post: documents.post.clone(),
        population: PopulationKey::decode(population.to_owned()),
        change,
    })))
}

/// A wire field value with the type its slot declares.
struct TypedRaw<'a> {
    value: &'a SnapshotValue,
    declared: &'a ValueType,
}

/// Whether a field is unchanged (FR-106 check 11, FR-106-AC-40): each value
/// compares by its declared type's own equality, so a Text compares by its
/// retained sequence under its profile and every other type as written.
fn typed_values_equal<'t>(
    left: Option<&TypedRaw<'t>>,
    right: Option<&TypedRaw<'t>>,
    field_type: &dyn Fn(&str, &str) -> Option<&'t ValueType>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<bool, Stop> {
    match (left, right) {
        (None, None) => Ok(true),
        (Some(left), Some(right)) => left.value.equals_by(
            right.value,
            Some(left.declared),
            field_type,
            bounds,
            storage,
        ),
        // A left-out optional member and an explicit `{"absent": {}}` admit as
        // the same Absent value, so they are equal; a present value is not.
        (Some(only), None) | (None, Some(only)) => {
            Ok(matches!(only.value.form(), RawForm::Absent))
        }
    }
}
