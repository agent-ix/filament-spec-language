// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-098: a replay argument as a kernel value of its parameter's declared
//! type.
//!
//! A [`WitnessValue`] tree is walked against the recompiled package's type
//! environment on an explicit heap stack, never the native stack in
//! proportion to its depth (ADR-030 D-1), and each node is built through the
//! kernel's value constructors. A value the declared type does not admit, in
//! shape, declaration, member, arity, range, length, scale or cardinality,
//! refuses `WrongValueKind` naming the parameter's position, before any
//! call. The conversion builds values under the route's execution context:
//! a decimal quantity's scale expansion is checked against `scale_expansion`,
//! each converted argument's occurrence count against `value_occurrences`, and
//! its node count by the run's conversion budget H.
//!
//! FR-277/FR-098: every helper event is charged to the run's conversion
//! budget H *before* its work, and the original `Cancel` is polled at each.
//! The conversion events, one unit each, are: `witness-preflight` per witness
//! node (preorder, before its local shape is read); `descriptor-query` per
//! declaration header (a record's, tuple's, union's or enum's, with its
//! conformance to the slot) and per field, position or enum member then read; and
//! `witness-materialization` per converted kernel node (a leaf before it is
//! built, an option, record, union or collection after its children). Membership of
//! an option payload or collection element is FSV's, spending H event by
//! event. The semantic counter stays per argument and separate: occurrences
//! against `value_occurrences`.

use filament_exact::{
    admit_text, form, from_admitted_slots, CollectionKind, CollectionType, ConstructionRefusal,
    Decimal, EffectiveId, EnumMember, FieldValue, IeeeValue, IeeeWidth, Integer, NodeKey,
    NumericMembershipFailure, ObjectId, ObjectReference, OptionValue, Outcome, Presence, Quantity,
    Rational, SemanticStop, Stop, TextPayload, Timestamp, UnionMember, UnionValue, UniverseId, Uuid, Value,
    ValueType,
};
use fsl_foundation::exec::Exec;
use filament_semantic_value::call::InputRefusal;
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::declaration::{CompositeDeclaration, CompositeShape, TypeEnvironment};
use filament_semantic_value::supplied_stop::{
    AttemptedCount, SuppliedCause, SuppliedContext, SuppliedEvent, SuppliedFailure, SuppliedLimit,
    SuppliedLimitKind, SuppliedLocus, SuppliedPhase, SuppliedRun, SuppliedStop,
};
use fsl_package::CheckedPackage;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::observation::{composite_bounds, population_universe_for};
use fsl_semantics::value::enumeration::mint_variant_id;
use ix_trace_rs::implements;
use std::collections::BTreeMap;

use super::ReplayRefusal;
use fsl_replay_spine::spine::run_value::unit_bound_defect;
use fsl_replay_base::witness::{QuantityMagnitude, WitnessSlot, WitnessValue};

/// Why a conversion stopped.
#[derive(Debug)]
pub(crate) enum Stopped {
    /// The value is refused input, or a broken invariant.
    Refusal(Box<ReplayRefusal>),
    /// A supplied-value conversion phase stopped before any call (FR-277).
    Supplied(SuppliedFailure),
}

impl From<ReplayRefusal> for Stopped {
    fn from(refusal: ReplayRefusal) -> Self {
        Self::Refusal(Box::new(refusal))
    }
}

impl From<SuppliedFailure> for Stopped {
    fn from(failure: SuppliedFailure) -> Self {
        Self::Supplied(failure)
    }
}

impl From<Box<SuppliedStop>> for Stopped {
    fn from(stop: Box<SuppliedStop>) -> Self {
        Self::Supplied(SuppliedFailure::Stop(stop))
    }
}

/// The converted arguments.
#[derive(Debug)]
pub(crate) struct Converted {
    /// One kernel value per argument, in parameter order.
    pub(crate) values: Vec<Value>,
    /// Every reference the arguments hold, as `(parameter position,
    /// reference)`, in parameter order and, within an argument, in the
    /// conversion's walk order.
    pub(super) references: Vec<(usize, ObjectReference)>,
}

/// An enum declaration of the checked graph: its node key and its members.
pub(crate) struct EnumDeclaration {
    pub(crate) key: NodeKey,
    pub(super) members: Vec<String>,
}

impl EnumDeclaration {
    /// The declared member identifiers.
    pub(super) fn members(&self) -> &[String] {
        &self.members
    }
}

/// Every enum declaration of `package`: the enum declaration nodes of its
/// checked graph and the model variant types of its scope. A variant type is
/// keyed by its checked node (FR-360 item 11), and its cases are in the
/// ascending UTF-8 byte order of their names.
#[implements("FSpec-FR-833-AC-11")]
pub(crate) fn enum_declarations(package: &CheckedPackage) -> Vec<EnumDeclaration> {
    let declared = package
        .checker_record()
        .scope()
        .enums()
        .iter()
        .map(|binding| EnumDeclaration {
            key: binding.declaration.key(),
            members: binding.declaration.declaration().members().to_vec(),
        });
    let variant_types = package
        .checked()
        .scope()
        .variant_types()
        .iter()
        .map(|variant_type| EnumDeclaration {
            key: variant_type.node().clone(),
            members: variant_type
                .cases()
                .iter()
                .map(|case| case.name().to_owned())
                .collect(),
        });
    declared.chain(variant_types).collect()
}

/// Whether `candidate`'s members are exactly `shape`'s variants.
fn declares_shape(candidate: &EnumDeclaration, shape: &filament_exact::EnumShape) -> bool {
    candidate.members.len() == shape.variants().count()
        && candidate
            .members
            .iter()
            .map(|case| mint_variant_id(candidate.key.clone(), case).ok())
            .eq(shape.variants().map(|variant| Some(variant.clone())))
}

/// The declaration whose members are exactly `shape`'s variants.
pub(super) fn declaration_of<'e>(
    enums: &'e [EnumDeclaration],
    shape: &filament_exact::EnumShape,
) -> Option<&'e EnumDeclaration> {
    enums
        .iter()
        .find(|candidate| declares_shape(candidate, shape))
}

/// Whether a node of `declared` converts to its value at once, with no
/// children to assemble after.
fn is_leaf(declared: &ValueType) -> bool {
    !matches!(
        declared,
        ValueType::Option(_) | ValueType::Composite(_) | ValueType::Collection(_)
    )
}

/// One slot's state while a record is assembled.
#[derive(Clone, Copy)]
enum Slot {
    Present,
    Absent,
    Null,
}

/// One pending step of the conversion.
enum Step<'a> {
    Convert {
        value: &'a WitnessValue,
        declared: &'a ValueType,
    },
    Option {
        payload_type: &'a ValueType,
        present: bool,
        position: u64,
    },
    Composite {
        key: NodeKey,
        slots: Vec<Slot>,
        position: u64,
    },
    Union {
        member: &'a UnionMember,
        count: usize,
        position: u64,
    },
    Collection {
        declared: &'a CollectionType,
        count: usize,
        position: u64,
    },
}

/// The conversion of one package's arguments.
struct Converter<'a, 'r> {
    types: &'a TypeEnvironment,
    /// The run's budgets and original handle: one for every argument.
    run: &'r mut SuppliedRun,
    /// The preorder position of the witness node being converted.
    position: u64,
    /// The latest event charged, which names an input refusal's event.
    last_event: SuppliedEvent,
    /// Witness nodes visited in the current argument, which numbers the
    /// preorder position of the next one.
    argument_nodes: u64,
    /// The checked composites by key bytes, built once: a record's wire
    /// declaration digest is resolved against it, never minted into a key.
    composites: BTreeMap<NodeKey, &'a CompositeDeclaration>,
    enums: Vec<EnumDeclaration>,
    /// The route's value limits, cancellation and storage owner.
    exec: &'a Exec<'a>,
    /// Where a reference's universe is read from.
    model: &'a ReferenceModel<'a>,
    /// The references converted so far, with their parameter positions.
    references: Vec<(usize, ObjectReference)>,
}

/// The selected models a reference argument's universe is read from
/// (FR-098: the universe of the declared `Reference<T>`'s object type).
pub(crate) struct ReferenceModel<'a> {
    selections: fsl_semantics::model::observation::ModelSelections<'a>,
    packages: &'a fsl_semantics::model::intake::ModelPackageInput,
    limits: ModelNormalizationLimits,
}

/// Where a reference argument's universe is read from, over `package`.
pub(crate) fn reference_model<'a>(
    compiled: &'a super::Recompiled,
    package: &'a CheckedPackage,
) -> ReferenceModel<'a> {
    ReferenceModel::new(package, &compiled.packages, compiled.model_limits)
}

impl<'a> ReferenceModel<'a> {
    /// The selected model owners used for reference universes and object
    /// environment admission.
    pub(super) const fn selections(
        &self,
    ) -> fsl_semantics::model::observation::ModelSelections<'a> {
        self.selections
    }

    /// The admitted domain packages used by this reference model.
    pub(super) const fn packages(&self) -> &'a fsl_semantics::model::intake::ModelPackageInput {
        self.packages
    }

    /// The normalization limits applied to its selected models.
    pub(super) const fn limits(&self) -> ModelNormalizationLimits {
        self.limits
    }

    /// FSpec FR-154 "Unit bounds": refuse a replayed value holding a quantity
    /// beyond a bound on the slot of a model record or tuple. The models are
    /// read only when a value is a container.
    #[implements("FR-098-AC-35")]
    fn admit_unit_bounds(&self, types: &TypeEnvironment, values: &[Value]) -> Result<(), Stopped> {
        let holds_container = values.iter().any(|value| {
            matches!(
                value,
                Value::Composite(_)
                    | Value::Union(_)
                    | Value::Option(_)
                    | Value::Collection(_)
                    | Value::Map(_)
            )
        });
        if !holds_container {
            return Ok(());
        }
        let bounds = composite_bounds(self.selections, self.packages, self.limits)
            .map_err(super::object_environment::environment_refusal)?;
        for (position, value) in values.iter().enumerate() {
            if let Some(defect) = unit_bound_defect(&bounds, types, value, None) {
                return Err(ReplayRefusal::UnitBound {
                    position,
                    defect: Box::new(defect),
                }
                .into());
            }
        }
        Ok(())
    }

    /// The models `package` selects, over the domain `packages` the request
    /// carries.
    pub(crate) fn new(
        package: &'a CheckedPackage,
        packages: &'a fsl_semantics::model::intake::ModelPackageInput,
        limits: ModelNormalizationLimits,
    ) -> Self {
        Self::from_selections(package.checker_record().model_inputs(), packages, limits)
    }

    /// The same reference-universe adapter for a package selected from
    /// authenticated checked-package bytes. Its model owner is the strict
    /// package projection, while the provided documents remain the caller's
    /// explicit domain evidence.
    pub(crate) fn from_selections(
        selections: fsl_semantics::model::observation::ModelSelections<'a>,
        packages: &'a fsl_semantics::model::intake::ModelPackageInput,
        limits: ModelNormalizationLimits,
    ) -> Self {
        Self {
            selections,
            packages,
            limits,
        }
    }

    /// A call that selects no model: no reference type can be declared.
    pub(crate) fn unselected() -> Self {
        static NONE: std::sync::OnceLock<fsl_semantics::model::intake::ModelPackageInput> =
            std::sync::OnceLock::new();
        Self {
            selections: fsl_semantics::model::observation::ModelSelections::from(
                &[] as &[filament_checked::model::domain_package::DomainPackageRef]
            ),
            packages: NONE.get_or_init(fsl_semantics::model::intake::ModelPackageInput::new),
            limits: fsl_replay_spine::spine::SpineLimits::default().model,
        }
    }

    fn universe(&self, object_type: EffectiveId) -> Result<UniverseId, Stopped> {
        population_universe_for(self.selections, self.packages, self.limits, object_type)
            .map_err(|failure| ReplayRefusal::Admission(failure).into())
    }
}

/// `values[i]` as a kernel value of `declared[i]`, for every parameter, under
/// the run's cumulative conversion budget H and its original handle.
pub(crate) fn convert_arguments(
    package: &CheckedPackage,
    declared: &[ValueType],
    values: &[WitnessValue],
    exec: &Exec,
    run: &mut SuppliedRun,
    model: &ReferenceModel<'_>,
) -> Result<Converted, Stopped> {
    convert_arguments_from_projection(
        package.checked().scope().types(),
        enum_declarations(package),
        declared,
        values,
        exec,
        run,
        model,
    )
}

/// Convert the same typed witness tree over a package-neutral checked type
/// projection, then apply the selected model's unit bounds. Source and strict
/// checked-package callers supply their own authoritative type and enum rows.
#[implements("FSpec-FR-833-AC-11", "FSpec-FR-347-AC-3")]
pub(crate) fn convert_arguments_from_projection(
    types: &TypeEnvironment,
    enums: Vec<EnumDeclaration>,
    declared: &[ValueType],
    values: &[WitnessValue],
    exec: &Exec,
    run: &mut SuppliedRun,
    model: &ReferenceModel<'_>,
) -> Result<Converted, Stopped> {
    let converted = convert_arguments_in(types, enums, declared, values, exec, run, model)?;
    model.admit_unit_bounds(types, &converted.values)?;
    Ok(converted)
}

/// [`convert_arguments`] over a type environment and its enum declarations
/// instead of a package's: no checked package can hold a union until its
/// FR-319 lowering exists, so a union's conversion is reached through here.
pub(super) fn convert_arguments_in(
    types: &TypeEnvironment,
    enums: Vec<EnumDeclaration>,
    declared: &[ValueType],
    values: &[WitnessValue],
    exec: &Exec,
    run: &mut SuppliedRun,
    model: &ReferenceModel<'_>,
) -> Result<Converted, Stopped> {
    let mut converter = Converter {
        types,
        run,
        position: 0,
        last_event: SuppliedEvent::WitnessPreflight,
        argument_nodes: 0,
        composites: types
            .composites()
            .map(|composite| (composite.key().clone(), composite))
            .collect(),
        enums,
        exec,
        model,
        references: Vec::new(),
    };
    let mut converted = Vec::with_capacity(values.len());
    for (parameter, (value, declared)) in values.iter().zip(declared).enumerate() {
        converter.position = 0;
        converter.argument_nodes = 0;
        let value = converter.convert(parameter, value, declared)?;
        converter.check_occurrences(parameter, &value)?;
        converted.push(value);
    }
    Ok(Converted {
        values: converted,
        references: converter.references,
    })
}

fn invariant(what: &'static str) -> Stopped {
    ReplayRefusal::Fault(InternalFault::new("replay", what)).into()
}

/// An integer leaf: the scalar `i128` form or an exact integer.
fn integer_of(value: &WitnessValue) -> Option<Integer> {
    match value {
        WitnessValue::Integer(number) => Some(Integer::from(*number)),
        WitnessValue::ExactInteger(number) => Some(number.clone()),
        _ => None,
    }
}

/// The refusal of a native payload the kernel's canonical constructor
/// refused, at the argument `parameter`.
fn native_payload(parameter: usize, refusal: ConstructionRefusal) -> Stopped {
    ReplayRefusal::NativePayload { parameter, refusal }.into()
}

/// A decimal scale as the kernel's `u32`.
fn scale_of(scale: &Integer) -> Option<u32> {
    scale.to_u64().and_then(|scale| u32::try_from(scale).ok())
}

impl<'a> Converter<'a, '_> {
    /// An input refusal of the current node, with the conversion phase's
    /// context: the argument, the latest event, the node's preorder position
    /// and the successful cumulative spend of H.
    fn wrong(&self, parameter: usize) -> Stopped {
        Box::new(SuppliedStop {
            context: SuppliedContext {
                phase: SuppliedPhase::Conversion,
                parameter: Some(parameter),
                event: Some(self.last_event),
                locus: Some(SuppliedLocus::Witness {
                    argument: parameter,
                    position: self.position,
                }),
                consumed: self.run.conversion_spent(),
            },
            cause: SuppliedCause::Input {
                refusal: InputRefusal::WrongValueKind { parameter },
                membership: None,
            },
        })
        .into()
    }

    /// Charge one conversion event to H before its work.
    fn charge(&mut self, parameter: usize, event: SuppliedEvent) -> Result<(), Stopped> {
        self.last_event = event;
        self.run.charge_conversion(
            parameter,
            event,
            SuppliedLocus::Witness {
                argument: parameter,
                position: self.position,
            },
        )?;
        Ok(())
    }

    /// Whether `value` is a member of `value_type` under the environment,
    /// one FSV event at a time against H and the run's original handle. A
    /// value that is not a member stops as the input refusal, a failed
    /// reservation as a storage stop, never as an undecided answer.
    fn admit(
        &mut self,
        parameter: usize,
        value_type: &ValueType,
        value: &Value,
    ) -> Result<(), Stopped> {
        self.run.admit(
            SuppliedPhase::Conversion,
            parameter,
            self.types,
            value_type,
            value,
        )?;
        Ok(())
    }

    /// The stop of a bounded numeric domain comparison at the current
    /// witness node: an operand over B, or the original handle's cancel.
    fn numeric_stop(&mut self, parameter: usize, failure: NumericMembershipFailure) -> Stopped {
        let locus = SuppliedLocus::Witness {
            argument: parameter,
            position: self.position,
        };
        match failure {
            NumericMembershipFailure::UnsupportedSize {
                operand,
                measured_bits,
                ..
            } => Stopped::Supplied(self.run.conversion_magnitude_stop(
                parameter,
                SuppliedEvent::WitnessMaterialization,
                locus,
                operand,
                measured_bits,
            )),
            NumericMembershipFailure::Cancelled(_) => {
                match self
                    .run
                    .check_cancelled(SuppliedPhase::Conversion, parameter)
                {
                    Err(failure) => Stopped::Supplied(failure),
                    Ok(()) => invariant("numeric-cancel-without-cancel"),
                }
            }
        }
    }

    /// Number the next witness node of the argument. The node count is bounded
    /// by the run's conversion budget H, which each node's preflight event
    /// charges before it is read.
    fn count_node(&mut self) {
        self.argument_nodes = self.argument_nodes.saturating_add(1);
    }

    /// The kernel stop of building one converted node, at argument
    /// `parameter`: the original handle's cancellation keeps its conversion
    /// phase context, and every other stop is the replay's own stop.
    fn built(&mut self, parameter: usize, outcome: Outcome<Value>) -> Result<Value, Stopped> {
        match outcome {
            Outcome::Completed(value) => Ok(value),
            Outcome::Stopped(stop) => Err(self.stopped(parameter, stop)),
        }
    }

    /// A kernel stop met while converting argument `parameter`.
    fn stopped(&mut self, parameter: usize, stop: Stop) -> Stopped {
        if matches!(stop, Stop::Cancelled { .. }) {
            if let Err(failure) = self
                .run
                .check_cancelled(SuppliedPhase::Conversion, parameter)
            {
                return Stopped::Supplied(failure);
            }
        }
        super::stop_refusal(stop, self.exec, "replay", "argument-conversion").into()
    }

    /// A kernel stop of building a node from the argument's own payload. A
    /// semantic refusal means the payload does not name a value of the slot,
    /// so the argument is the wrong kind; every other stop is the run's stop
    /// and never reads as a wrong kind.
    fn stop_or_wrong(&mut self, parameter: usize, stop: Stop) -> Stopped {
        match stop {
            Stop::Semantic(_) => self.wrong(parameter),
            Stop::ValueLimit { .. } | Stop::Cancelled { .. } | Stop::Physical(_) => {
                self.stopped(parameter, stop)
            }
        }
    }

    /// The converted argument's semantic occurrence count against
    /// `value_occurrences` (FR-098): the denied amount is the count reached.
    fn check_occurrences(&self, parameter: usize, value: &Value) -> Result<(), Stopped> {
        let bound = self.exec.bounds().limits().value_occurrences;
        let occurrences = value.occ();
        if occurrences <= Integer::from(bound) {
            return Ok(());
        }
        let reached = occurrences.to_u64();
        Err(Box::new(SuppliedStop {
            context: SuppliedContext {
                phase: SuppliedPhase::Conversion,
                parameter: Some(parameter),
                event: Some(SuppliedEvent::ValueOccurrence),
                locus: None,
                consumed: 0,
            },
            cause: SuppliedCause::Limit(SuppliedLimit {
                limit_kind: SuppliedLimitKind::ValueOccurrences,
                limit: bound,
                next_charge: reached.unwrap_or(u64::MAX),
                counter: reached.map_or(AttemptedCount::Overflow, AttemptedCount::Count),
                operand: None,
            }),
        })
        .into())
    }

    /// Convert argument `parameter`.
    fn convert(
        &mut self,
        parameter: usize,
        root: &'a WitnessValue,
        declared: &'a ValueType,
    ) -> Result<Value, Stopped> {
        let mut pending = vec![Step::Convert {
            value: root,
            declared,
        }];
        let mut values: Vec<Value> = Vec::new();
        while let Some(step) = pending.pop() {
            match step {
                Step::Convert { value, declared } => {
                    self.position = self.argument_nodes;
                    self.charge(parameter, SuppliedEvent::WitnessPreflight)?;
                    self.count_node();
                    if is_leaf(declared) {
                        self.charge(parameter, SuppliedEvent::WitnessMaterialization)?;
                    }
                    self.node(parameter, value, declared, &mut pending, &mut values)?;
                }
                Step::Option {
                    payload_type,
                    present,
                    position,
                } => {
                    self.position = position;
                    self.charge(parameter, SuppliedEvent::WitnessMaterialization)?;
                    let payload = if present {
                        Some(values.pop().ok_or_else(|| invariant("converted-payload"))?)
                    } else {
                        None
                    };
                    let option = match payload {
                        None => OptionValue::construct_admitted(
                            payload_type.clone(),
                            None,
                            self.exec.bounds(),
                            self.exec.storage().budget(),
                        ),
                        // FR-359 item 5: the payload is admitted by conformance
                        // under the environment, so a child of the payload's
                        // record keeps its own type. `OptionValue::present`
                        // is the exact test.
                        Some(payload) => {
                            // A union payload was converted against exactly
                            // this slot's union (a union conforms to nothing
                            // else), so its subtree needs no second walk per
                            // enclosing option: that walk would make a
                            // depth-n chain quadratic. The argument's final
                            // membership still walks it once.
                            if !matches!(payload, Value::Union(_)) {
                                self.admit(parameter, payload_type, &payload)?;
                            }
                            OptionValue::construct_admitted(
                                payload_type.clone(),
                                Some(payload),
                                self.exec.bounds(),
                                self.exec.storage().budget(),
                            )
                        }
                    };
                    values.push(self.built(parameter, option)?);
                }
                Step::Composite {
                    key,
                    slots,
                    position,
                } => {
                    self.position = position;
                    self.charge(parameter, SuppliedEvent::WitnessMaterialization)?;
                    let present = slots
                        .iter()
                        .filter(|slot| matches!(slot, Slot::Present))
                        .count();
                    let start = values
                        .len()
                        .checked_sub(present)
                        .ok_or_else(|| invariant("converted-slots"))?;
                    let mut built = values.split_off(start).into_iter();
                    let slots = slots
                        .into_iter()
                        .map(|slot| match slot {
                            Slot::Present => built.next().map(FieldValue::Present),
                            Slot::Absent => Some(FieldValue::Absent),
                            Slot::Null => Some(FieldValue::Null),
                        })
                        .collect::<Option<Box<[_]>>>()
                        .ok_or_else(|| invariant("converted-slots"))?;
                    let record = from_admitted_slots(
                        key,
                        slots,
                        self.exec.bounds(),
                        self.exec.storage().budget(),
                    );
                    values.push(self.built(parameter, record)?);
                }
                Step::Union {
                    member,
                    count,
                    position,
                } => {
                    self.position = position;
                    self.charge(parameter, SuppliedEvent::WitnessMaterialization)?;
                    let start = values
                        .len()
                        .checked_sub(count)
                        .ok_or_else(|| invariant("converted-payload"))?;
                    let payload = values.split_off(start);
                    let union = UnionValue::construct_admitted(
                        member.clone(),
                        payload,
                        self.exec.bounds(),
                        self.exec.storage().budget(),
                    );
                    values.push(self.built(parameter, union)?);
                }
                Step::Collection {
                    declared,
                    count,
                    position,
                } => {
                    self.position = position;
                    self.charge(parameter, SuppliedEvent::WitnessMaterialization)?;
                    let start = values
                        .len()
                        .checked_sub(count)
                        .ok_or_else(|| invariant("converted-elements"))?;
                    let elements = values.split_off(start);
                    // Each element is admitted by conformance under the
                    // environment (FR-359 item 5), then formed: forming
                    // checks the declared cardinality and collapses a
                    // duplicate the kernel's equality relates, which a set or
                    // ordered set refuses.
                    for element in &elements {
                        if !matches!(element, Value::Union(_)) {
                            self.admit(parameter, declared.element(), element)?;
                        }
                    }
                    let formed = form(
                        declared,
                        elements,
                        self.exec.bounds(),
                        self.exec.storage().budget(),
                    );
                    match formed {
                        Outcome::Completed(Value::Collection(formed)) => {
                            let unique = matches!(
                                declared.kind(),
                                CollectionKind::Set | CollectionKind::OrderedSet
                            );
                            if unique && formed.elements().len() != count {
                                return Err(self.wrong(parameter));
                            }
                            values.push(Value::Collection(formed));
                        }
                        // A cancel, deadline or bound stop is the run's stop,
                        // never a wrong-value-kind refusal of the argument.
                        Outcome::Stopped(stop @ (Stop::Cancelled { .. }
                        | Stop::ValueLimit { .. }
                        | Stop::Physical(_))) => return Err(self.stopped(parameter, stop)),
                        Outcome::Completed(_) | Outcome::Stopped(Stop::Semantic(_)) => {
                            return Err(self.wrong(parameter))
                        }
                    }
                }
            }
        }
        match (values.pop(), values.is_empty()) {
            (Some(value), true) => Ok(value),
            _ => Err(invariant("one-converted-argument")),
        }
    }

    /// Convert one node: a leaf is pushed as a value; a composite pushes the
    /// steps that convert its parts and then assemble them.
    fn node(
        &mut self,
        parameter: usize,
        value: &'a WitnessValue,
        declared: &'a ValueType,
        pending: &mut Vec<Step<'a>>,
        values: &mut Vec<Value>,
    ) -> Result<(), Stopped> {
        match (declared, value) {
            (ValueType::Boolean, WitnessValue::Boolean(flag)) => {
                values.push(Value::Boolean(*flag));
            }
            (ValueType::Integer, _) => {
                values.push(Value::Integer(
                    integer_of(value).ok_or_else(|| self.wrong(parameter))?,
                ));
            }
            // The declared domain of an Integer or Rational leaf is compared
            // under the caller's magnitude bound B (FR-277), never
            // unbounded. An argument's root leaf is decided by supplied
            // admission, which stops an operand over B on its charged value
            // visit; a leaf inside a record or tuple is compared here.
            (ValueType::Int(interval), _) => {
                let number = integer_of(value).ok_or_else(|| self.wrong(parameter))?;
                if self.position != 0 {
                    let bits = self.run.numeric_magnitude_bits();
                    let cancel = self.run.cancel().clone();
                    let inside = interval
                        .try_contains_bounded(&number, bits, &cancel)
                        .map_err(|failure| self.numeric_stop(parameter, failure))?;
                    if !inside {
                        return Err(self.wrong(parameter));
                    }
                }
                values.push(Value::Integer(number));
            }
            (
                ValueType::Rational(domain),
                WitnessValue::Rational {
                    numerator,
                    denominator,
                },
            ) => {
                let rational = Rational::from_parts(
                    numerator,
                    denominator,
                    self.exec.bounds(),
                    self.exec.storage().budget(),
                )
                .map_err(|stop| self.stop_or_wrong(parameter, stop))?;
                if self.position != 0 {
                    let bits = self.run.numeric_magnitude_bits();
                    let cancel = self.run.cancel().clone();
                    let inside = domain
                        .try_contains_bounded(&rational, bits, &cancel)
                        .map_err(|failure| self.numeric_stop(parameter, failure))?;
                    if !inside {
                        return Err(self.wrong(parameter));
                    }
                }
                values.push(Value::Rational(rational));
            }
            (ValueType::Decimal(decimal_type), WitnessValue::Decimal { coefficient, scale }) => {
                let scale = scale_of(scale).ok_or_else(|| self.wrong(parameter))?;
                let decimal = Decimal::from_coefficient(
                    coefficient.clone(),
                    scale,
                    self.exec.bounds(),
                    self.exec.storage().budget(),
                )
                .map_err(|stop| self.stop_or_wrong(parameter, stop))?;
                if !decimal_type.contains(&decimal) {
                    return Err(self.wrong(parameter));
                }
                values.push(Value::Decimal(decimal));
            }
            (ValueType::Float(float_type), WitnessValue::Float32(bits)) => {
                if float_type.width() != IeeeWidth::Binary32 {
                    return Err(self.wrong(parameter));
                }
                values.push(Value::Float(IeeeValue::binary32(*bits)));
            }
            (ValueType::Float(float_type), WitnessValue::Float64(bits)) => {
                if float_type.width() != IeeeWidth::Binary64 {
                    return Err(self.wrong(parameter));
                }
                values.push(Value::Float(IeeeValue::binary64(*bits)));
            }
            (
                ValueType::Quantity(unit),
                WitnessValue::Quantity {
                    magnitude,
                    unit: wire,
                },
            ) => {
                if wire != unit {
                    return Err(self.wrong(parameter));
                }
                let magnitude = self.magnitude(parameter, magnitude)?;
                values.push(Value::Quantity(Quantity::new(magnitude, unit.clone())));
            }
            // FR-056: the kernel's canonical constructor decides the payload
            // text; its typed refusal is the cause beneath
            // `invalid_runtime_input`/`invalid-value`.
            (ValueType::Uuid, WitnessValue::Uuid(text)) => {
                let bound = Uuid::from_canonical_text(text)
                    .map_err(|refusal| native_payload(parameter, refusal))?;
                values.push(Value::Uuid(bound));
            }
            (ValueType::Timestamp, WitnessValue::Timestamp(text)) => {
                let bound = Timestamp::from_canonical_text(
                    text,
                    self.exec.bounds(),
                    self.exec.storage().budget(),
                )
                .map_err(|stop| match stop {
                    Stop::Semantic(SemanticStop::Construction(refusal)) => {
                        native_payload(parameter, refusal)
                    }
                    other => self.stop_or_wrong(parameter, other),
                })?;
                values.push(Value::Timestamp(bound));
            }
            // A String is any Unicode scalar sequence, kept exactly: no payload
            // refusal exists (FR-056). It fits only a String slot.
            (ValueType::String, WitnessValue::String(text)) => {
                values.push(Value::String(text.clone()));
            }
            (ValueType::Text(text_type), WitnessValue::Text(text)) => {
                let payload =
                    TextPayload::from_utf8(text.as_bytes()).map_err(|_| self.wrong(parameter))?;
                match admit_text(
                    &payload,
                    text_type,
                    self.exec.bounds(),
                    self.exec.storage().budget(),
                ) {
                    Outcome::Completed(admitted) => values.push(Value::Text(admitted)),
                    Outcome::Stopped(stop) => {
                        return Err(self.stop_or_wrong(parameter, stop));
                    }
                }
            }
            (
                ValueType::Enum(shape),
                WitnessValue::Enum {
                    declaration,
                    member,
                },
            ) => {
                self.charge(parameter, SuppliedEvent::DescriptorQuery)?;
                let index = self
                    .enums
                    .iter()
                    .position(|candidate| {
                        declares_shape(candidate, shape) && candidate.key == *declaration
                    })
                    .ok_or_else(|| self.wrong(parameter))?;
                self.charge(parameter, SuppliedEvent::DescriptorQuery)?;
                let owner = self.enums.get(index).ok_or_else(|| self.wrong(parameter))?;
                if !owner.members.contains(member) {
                    return Err(self.wrong(parameter));
                }
                let variant = mint_variant_id(
                    owner.key.clone(),
                    member,
                    self.exec.bounds(),
                    self.exec.storage().budget(),
                )
                .map_err(|stop| self.stop_or_wrong(parameter, stop))?;
                let rank = shape.rank(&variant).ok_or_else(|| self.wrong(parameter))?;
                let member = EnumMember::construct(
                    variant,
                    rank,
                    self.exec.bounds(),
                    self.exec.storage().budget(),
                )
                .map_err(|stop| self.stop_or_wrong(parameter, stop))?;
                values.push(Value::Enum(member));
            }
            (
                ValueType::Reference(object_type),
                WitnessValue::Reference {
                    universe,
                    object_type: wire_type,
                    identity,
                },
            ) => {
                // FR-098: value shape (matched above), then universe
                // correspondence, then conformance, as FR-100 orders them.
                let required = self.model.universe(object_type.clone())?;
                if &required != universe {
                    return Err(ReplayRefusal::ForeignReference {
                        position: parameter,
                        required,
                        supplied: universe.clone(),
                    }
                    .into());
                }
                // The supplied type is the model's object type of that id, if
                // the model has one; it is never minted from the wire digest.
                let supplied_type = self
                    .types
                    .object_types()
                    .map(|declaration| declaration.key())
                    .find(|key| key == wire_type);
                let Some(supplied_type) = supplied_type else {
                    return Err(self.wrong(parameter));
                };
                if !self
                    .types
                    .conforms(supplied_type.clone(), object_type.clone())
                {
                    return Err(self.wrong(parameter));
                }
                let identity =
                    String::from_utf8(identity.clone()).map_err(|_| self.wrong(parameter))?;
                let object = ObjectId::construct(
                    identity,
                    self.exec.bounds(),
                    self.exec.storage().budget(),
                )
                .map_err(|stop| self.stop_or_wrong(parameter, stop))?;
                let reference = ObjectReference::construct(
                    universe.clone(),
                    supplied_type,
                    object,
                    self.exec.bounds(),
                    self.exec.storage().budget(),
                )
                .map_err(|stop| self.stop_or_wrong(parameter, stop))?;
                self.references.push((parameter, reference.clone()));
                values.push(Value::Reference(reference));
            }
            (ValueType::Option(payload_type), WitnessValue::Option(inner)) => {
                pending.push(Step::Option {
                    payload_type,
                    present: inner.is_some(),
                    position: self.position,
                });
                if let Some(inner) = inner {
                    pending.push(Step::Convert {
                        value: inner,
                        declared: payload_type,
                    });
                }
            }
            (
                ValueType::Composite(slot_key),
                WitnessValue::Record {
                    declaration,
                    fields,
                },
            ) => {
                let types: &'a TypeEnvironment = self.types;
                // FR-359 item 7: the record is decoded by the declaration its
                // own `declaration` names, and its fields read by name against
                // that declaration's fields, not the slot's. It is then
                // admitted at the slot by conformance.
                // The wire digest is resolved by lookup against the already
                // checked composites (FR-087-AC-6), never minted into a key.
                self.charge(parameter, SuppliedEvent::DescriptorQuery)?;
                let record = *self
                    .composites
                    .get(declaration)
                    .ok_or_else(|| self.wrong(parameter))?;
                let key = record.key();
                if !types.composite_conforms(key.clone(), slot_key.clone()) {
                    return Err(self.wrong(parameter));
                }
                let CompositeShape::Record(declared_fields) = record.shape() else {
                    return Err(self.wrong(parameter));
                };
                if fields.len() != declared_fields.len() {
                    return Err(self.wrong(parameter));
                }
                let mut slots = Vec::with_capacity(fields.len());
                let mut present = Vec::new();
                for (field, declared_field) in fields.iter().zip(declared_fields) {
                    self.charge(parameter, SuppliedEvent::DescriptorQuery)?;
                    if field.name != declared_field.name() {
                        return Err(self.wrong(parameter));
                    }
                    let optional = declared_field.presence() == Presence::Optional;
                    match &field.slot {
                        WitnessSlot::Present(inner) => {
                            slots.push(Slot::Present);
                            present.push(Step::Convert {
                                value: inner,
                                declared: declared_field.value_type(),
                            });
                        }
                        WitnessSlot::Absent if optional => slots.push(Slot::Absent),
                        WitnessSlot::Null if optional => slots.push(Slot::Null),
                        WitnessSlot::Absent | WitnessSlot::Null => {
                            return Err(self.wrong(parameter))
                        }
                    }
                }
                pending.push(Step::Composite {
                    key: key.clone(),
                    slots,
                    position: self.position,
                });
                pending.extend(present.into_iter().rev());
            }
            (
                ValueType::Composite(key),
                WitnessValue::Tuple {
                    declaration,
                    components,
                },
            ) => {
                let types: &'a TypeEnvironment = self.types;
                self.charge(parameter, SuppliedEvent::DescriptorQuery)?;
                let tuple = types
                    .composite(key.clone())
                    .ok_or_else(|| self.wrong(parameter))?;
                let CompositeShape::Tuple(positions) = tuple.shape() else {
                    return Err(self.wrong(parameter));
                };
                if declaration != key || components.len() != positions.len() {
                    return Err(self.wrong(parameter));
                }
                for _ in positions {
                    self.charge(parameter, SuppliedEvent::DescriptorQuery)?;
                }
                pending.push(Step::Composite {
                    key: key.clone(),
                    slots: vec![Slot::Present; components.len()],
                    position: self.position,
                });
                pending.extend(
                    components
                        .iter()
                        .zip(positions)
                        .rev()
                        .map(|(value, declared)| Step::Convert { value, declared }),
                );
            }
            // FR-321: a union value is decoded by the union its slot declares,
            // whose settled key the wire declaration must name, and by the
            // member the wire names among that union's sealed members. A
            // union takes no part in generalization, so no other declaration
            // is admitted at the slot.
            (
                ValueType::Composite(slot_key),
                WitnessValue::Union {
                    declaration,
                    member,
                    components,
                },
            ) => {
                let types: &'a TypeEnvironment = self.types;
                self.charge(parameter, SuppliedEvent::DescriptorQuery)?;
                let settled = types
                    .union_key(slot_key.clone())
                    .ok_or_else(|| self.wrong(parameter))?;
                if declaration != &settled {
                    return Err(self.wrong(parameter));
                }
                let (_, declared) = types
                    .union_member_named(slot_key.clone(), member)
                    .ok_or_else(|| self.wrong(parameter))?;
                let binding = declared.member().ok_or_else(|| self.wrong(parameter))?;
                let positions = declared.positions();
                if components.len() != positions.len() {
                    return Err(self.wrong(parameter));
                }
                for _ in positions {
                    self.charge(parameter, SuppliedEvent::DescriptorQuery)?;
                }
                pending.push(Step::Union {
                    member: binding,
                    count: components.len(),
                    position: self.position,
                });
                pending.extend(
                    components
                        .iter()
                        .zip(positions)
                        .rev()
                        .map(|(value, declared)| Step::Convert { value, declared }),
                );
            }
            (ValueType::Collection(declared), _) => {
                let (kind, elements) = match value {
                    WitnessValue::Sequence(elements) => (CollectionKind::Sequence, elements),
                    WitnessValue::OrderedSet(elements) => (CollectionKind::OrderedSet, elements),
                    WitnessValue::Set(elements) => (CollectionKind::Set, elements),
                    WitnessValue::Bag(elements) => (CollectionKind::Bag, elements),
                    _ => return Err(self.wrong(parameter)),
                };
                if declared.kind() != kind {
                    return Err(self.wrong(parameter));
                }
                pending.push(Step::Collection {
                    declared,
                    count: elements.len(),
                    position: self.position,
                });
                pending.extend(elements.iter().rev().map(|value| Step::Convert {
                    value,
                    declared: declared.element(),
                }));
            }
            // A declared type no witness value is a value of (a population)
            // refuses; so does every pairing of a declared type with a value
            // of another form.
            _ => return Err(self.wrong(parameter)),
        }
        Ok(())
    }

    /// A quantity's magnitude as the kernel's exact rational. A decimal
    /// magnitude `c`/`10^s` expands a power of ten, so its scale is checked
    /// against the route's `scale_expansion` limit first.
    fn magnitude(
        &mut self,
        parameter: usize,
        magnitude: &QuantityMagnitude,
    ) -> Result<Rational, Stopped> {
        let exec = self.exec;
        match magnitude {
            QuantityMagnitude::Rational {
                numerator,
                denominator,
            } => Rational::from_parts(
                numerator,
                denominator,
                exec.bounds(),
                exec.storage().budget(),
            )
            .map_err(|stop| self.stop_or_wrong(parameter, stop)),
            QuantityMagnitude::Decimal { coefficient, scale } => {
                let exponent = scale.to_u64().ok_or_else(|| self.wrong(parameter))?;
                let scale_expansion = exec.bounds().limits().scale_expansion;
                if exponent > scale_expansion {
                    return Err(Box::new(SuppliedStop {
                        context: SuppliedContext {
                            phase: SuppliedPhase::Conversion,
                            parameter: Some(parameter),
                            event: Some(SuppliedEvent::WitnessMaterialization),
                            locus: Some(SuppliedLocus::Witness {
                                argument: parameter,
                                position: self.position,
                            }),
                            consumed: 0,
                        },
                        cause: SuppliedCause::Limit(SuppliedLimit {
                            limit_kind: SuppliedLimitKind::ScaleExpansion,
                            limit: scale_expansion,
                            next_charge: exponent,
                            counter: AttemptedCount::Count(exponent),
                            operand: None,
                        }),
                    })
                    .into());
                }
                let denominator =
                    Integer::power_of_ten(exponent, exec.bounds(), exec.storage().budget())
                        .map_err(|stop| self.stop_or_wrong(parameter, stop))?;
                Rational::from_parts(
                    coefficient,
                    &denominator,
                    exec.bounds(),
                    exec.storage().budget(),
                )
                .map_err(|stop| self.stop_or_wrong(parameter, stop))
            }
        }
    }
}
