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
//! call. The conversion builds values under the route's bounds and builder
//! storage: a decimal quantity's scale expansion is checked against
//! `scale_expansion`, and the converted occurrence count against
//! `value_occurrences`.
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
//! event. The occurrence count stays per argument, against
//! `value_occurrences`.

use filament_exact::{
    admit_text, form, from_admitted_slots, Bounds, CollectionKind, CollectionType,
    ConstructionRefusal, Decimal, EffectiveId, EnumMember, FieldValue, IeeeValue, IeeeWidth,
    Integer, LimitKind, Needed, NodeKey, NumericMembershipFailure, ObjectId, ObjectReference,
    OptionValue, Outcome, Presence, Quantity, Rational, SemanticStop, Stop, StorageBudget,
    TextPayload, Timestamp, UnionMember, UnionValue, UniverseId, Uuid, Value, ValueType,
};
use filament_semantic_value::call::InputRefusal;
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::declaration::{CompositeDeclaration, CompositeShape, TypeEnvironment};
use filament_semantic_value::supplied_stop::{
    AttemptedCount, SuppliedCause, SuppliedContext, SuppliedEvent, SuppliedFailure, SuppliedLimit,
    SuppliedLimitKind, SuppliedLocus, SuppliedPhase, SuppliedRun, SuppliedStop,
};
use fsl_package::CheckedPackage;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::observation::{
    composite_bounds, population_universe_for, AdmissionFailure,
};
use fsl_semantics::value::enumeration::mint_variant_id;
use ix_trace_rs::implements;
use std::collections::BTreeMap;

use super::ReplayRefusal;
use fsl_replay_base::witness::{QuantityMagnitude, WitnessSlot, WitnessValue};
use fsl_replay_spine::spine::run_value::{unit_bound_defect, UnitBoundStop};

/// Why a conversion stopped.
#[derive(Debug)]
pub(crate) enum Stopped {
    /// The value is refused input, or a broken invariant.
    Refusal(Box<ReplayRefusal>),
    /// A supplied-value conversion phase stopped before any call (FR-277).
    Supplied(SuppliedFailure),
    /// A kernel constructor stopped at a value limit, the route's storage or
    /// a cancellation: the stop, carried to the caller's context.
    Kernel(fsl_foundation::stop_record::StopRecord),
}

impl From<ReplayRefusal> for Stopped {
    fn from(refusal: ReplayRefusal) -> Self {
        Self::Refusal(Box::new(refusal))
    }
}

/// A kernel stop of the conversion phase. A value limit is the phase's pre-call
/// limit (FR-098-AC-9); [`Converter::located`] adds the argument it stopped at.
/// Storage and cancellation are carried as the stops they are.
fn kernel_stop(stop: Stop) -> Stopped {
    if let Stop::ValueLimit {
        limit,
        bound,
        needed,
    } = stop
    {
        let (next_charge, counter) = match needed {
            Needed::Exact(amount) | Needed::AtLeast(amount) => {
                (amount, AttemptedCount::Count(amount))
            }
            Needed::Unrepresentable => (u64::MAX, AttemptedCount::Overflow),
        };
        return Box::new(SuppliedStop {
            context: SuppliedContext {
                phase: SuppliedPhase::Conversion,
                parameter: None,
                event: None,
                locus: None,
                consumed: 0,
            },
            cause: SuppliedCause::Limit(SuppliedLimit {
                limit_kind: match limit {
                    LimitKind::ValueOccurrences => SuppliedLimitKind::ValueOccurrences,
                    LimitKind::ScaleExpansion => SuppliedLimitKind::ScaleExpansion,
                    kind => SuppliedLimitKind::Value(kind),
                },
                limit: bound,
                next_charge,
                counter,
                operand: None,
            }),
        })
        .into();
    }
    match fsl_foundation::stop_record::StopRecord::from_kernel(
        stop,
        fsl_replay_spine::route::BUILDER_BYTES_SETTING,
    ) {
        Ok(record) => Stopped::Kernel(record),
        Err(filament_exact::NotAStop(stop)) => Stopped::Refusal(Box::new(
            ReplayRefusal::NativeExpansion(fsl_eval::simulation::ExpansionFailure::from_stop(stop)),
        )),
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

/// Whether `candidate`'s members are exactly `shape`'s variants. A case
/// name the kernel refuses as an identifier names no variant; a limit or
/// cancellation stop is carried.
fn declares_shape(
    candidate: &EnumDeclaration,
    shape: &filament_exact::EnumShape,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<bool, Stop> {
    if candidate.members.len() != shape.variants().count() {
        return Ok(false);
    }
    for (case, variant) in candidate.members.iter().zip(shape.variants()) {
        match mint_variant_id(candidate.key.clone(), case, bounds, storage) {
            Ok(minted) if minted == *variant => {}
            Ok(_) | Err(Stop::Semantic(_)) => return Ok(false),
            Err(stop) => return Err(stop),
        }
    }
    Ok(true)
}

/// The declaration whose members are exactly `shape`'s variants.
pub(super) fn declaration_of<'e>(
    enums: &'e [EnumDeclaration],
    shape: &filament_exact::EnumShape,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<&'e EnumDeclaration>, Stop> {
    for candidate in enums {
        if declares_shape(candidate, shape, bounds, storage)? {
            return Ok(Some(candidate));
        }
    }
    Ok(None)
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
    /// Nodes converted so far in the current argument: the next node's
    /// preorder position.
    argument_nodes: u64,
    /// The checked composites by key bytes, built once: a record's wire
    /// declaration digest is resolved against it, never minted into a key.
    composites: BTreeMap<NodeKey, &'a CompositeDeclaration>,
    enums: Vec<EnumDeclaration>,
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
    fn admit_unit_bounds(
        &self,
        types: &TypeEnvironment,
        values: &[Value],
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<(), Stopped> {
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
        let declared =
            composite_bounds(self.selections, self.packages, self.limits, bounds, storage)
                .map_err(admission_stop)?;
        for (position, value) in values.iter().enumerate() {
            let defect = unit_bound_defect(&declared, types, value, None, (bounds, storage))
                .map_err(|stop| match stop {
                    UnitBoundStop::Stopped(stop) => kernel_stop(stop),
                    UnitBoundStop::Refused(refusal) => {
                        Stopped::from(ReplayRefusal::PackageEvidence(refusal))
                    }
                })?;
            if let Some(defect) = defect {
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

    fn universe(
        &self,
        object_type: EffectiveId,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<UniverseId, Stopped> {
        population_universe_for(
            self.selections,
            self.packages,
            self.limits,
            object_type,
            bounds,
            storage,
        )
        .map_err(|failure| match failure {
            AdmissionFailure::Stopped(stop) => kernel_stop(stop),
            AdmissionFailure::Recorded(record) => Stopped::Kernel(record),
            failure @ (AdmissionFailure::Refused(_)
            | AdmissionFailure::Incomplete(_)
            | AdmissionFailure::Fault(_)) => ReplayRefusal::Admission(failure).into(),
        })
    }
}

/// `values[i]` as a kernel value of `declared[i]`, for every parameter, under
/// the run's cumulative conversion budget H and its original handle.
pub(crate) fn convert_arguments(
    package: &CheckedPackage,
    declared: &[ValueType],
    values: &[WitnessValue],
    run: &mut SuppliedRun,
    model: &ReferenceModel<'_>,
) -> Result<Converted, Stopped> {
    convert_arguments_from_projection(
        package.checked().scope().types(),
        enum_declarations(package),
        declared,
        values,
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
    run: &mut SuppliedRun,
    model: &ReferenceModel<'_>,
) -> Result<Converted, Stopped> {
    let converted = convert_arguments_in(types, enums, declared, values, run, model)?;
    model.admit_unit_bounds(types, &converted.values, run.bounds(), run.storage())?;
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
        model,
        references: Vec::new(),
    };
    let mut converted = Vec::with_capacity(values.len());
    for (parameter, (value, declared)) in values.iter().zip(declared).enumerate() {
        converter.position = 0;
        converter.argument_nodes = 0;
        let value = converter
            .convert(parameter, value, declared)
            .and_then(|value| {
                converter.check_occurrences(parameter, &value)?;
                Ok(value)
            })
            .map_err(|stopped| converter.located(parameter, stopped))?;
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

/// A model admission failure: a stop of the caller's bounds is carried as
/// the kernel stop it is, every other failure is the environment's refusal.
fn admission_stop(failure: AdmissionFailure) -> Stopped {
    use super::object_environment::AdmissionStop;
    match super::object_environment::environment_refusal_or_stop(failure) {
        Ok(refusal) => refusal.into(),
        Err(AdmissionStop::Kernel(stop)) => kernel_stop(stop),
        Err(AdmissionStop::Recorded(record)) => Stopped::Kernel(record),
    }
}

/// An integer leaf: the scalar `i128` form or an exact integer, copied under
/// the run's bounds.
fn integer_of(
    value: &WitnessValue,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<Integer>, Stop> {
    match value {
        WitnessValue::Integer(number) => Ok(Some(Integer::from(*number))),
        WitnessValue::ExactInteger(number) => number.checked_copy(bounds, storage).map(Some),
        _ => Ok(None),
    }
}

/// The refusal of a native payload the kernel's canonical constructor
/// refused, at the argument `parameter`.
/// A kernel constructor's outcome: its stop is carried as the stop it is.
fn completed(outcome: Outcome<Value>) -> Result<Value, Stopped> {
    match outcome {
        Outcome::Completed(value) => Ok(value),
        Outcome::Stopped(stop) => Err(kernel_stop(stop)),
    }
}

fn native_payload(parameter: usize, refusal: ConstructionRefusal) -> Stopped {
    ReplayRefusal::NativePayload { parameter, refusal }.into()
}

/// A decimal scale as the kernel's `u32`.
fn scale_of(scale: &Integer) -> Option<u32> {
    scale.to_u64().and_then(|scale| u32::try_from(scale).ok())
}

impl<'a> Converter<'a, '_> {
    /// A kernel constructor's result at the current node: a semantic refusal
    /// is the node's input refusal; a limit, storage or cancellation stop is
    /// carried as the stop it is.
    fn built<T>(&self, parameter: usize, result: Result<T, Stop>) -> Result<T, Stopped> {
        match result {
            Ok(value) => Ok(value),
            Err(Stop::Semantic(_)) => Err(self.wrong(parameter)),
            Err(stop) => Err(kernel_stop(stop)),
        }
    }

    /// An integer leaf copied under the run's bounds, or the node's input
    /// refusal when the witness holds no integer.
    fn integer(&self, parameter: usize, value: &WitnessValue) -> Result<Integer, Stopped> {
        integer_of(value, self.run.bounds(), self.run.storage())
            .map_err(kernel_stop)?
            .ok_or_else(|| self.wrong(parameter))
    }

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

    /// A kernel value limit of argument `parameter` with the event and the node
    /// it stopped at. Every other stop already carries its own context.
    #[implements("FR-098-AC-9")]
    fn located(&self, parameter: usize, stopped: Stopped) -> Stopped {
        let Stopped::Supplied(SuppliedFailure::Stop(mut stop)) = stopped else {
            return stopped;
        };
        if stop.context.parameter.is_none() {
            let occurrences = stop
                .limit()
                .is_some_and(|limit| limit.limit_kind == SuppliedLimitKind::ValueOccurrences);
            stop.context.parameter = Some(parameter);
            if occurrences {
                stop.context.event = Some(SuppliedEvent::ValueOccurrence);
            } else {
                stop.context.event = Some(self.last_event);
                stop.context.locus = Some(SuppliedLocus::Witness {
                    argument: parameter,
                    position: self.position,
                });
                stop.context.consumed = self.run.conversion_spent();
            }
        }
        stop.into()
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

    /// Move to the next converted node of the argument.
    fn next_node(&mut self) {
        self.argument_nodes = self.argument_nodes.saturating_add(1);
    }

    /// The converted argument's semantic occurrence count against
    /// `value_occurrences` (FR-098): the denied amount is the count reached.
    fn check_occurrences(&self, parameter: usize, value: &Value) -> Result<(), Stopped> {
        let occurrences = value
            .occ(self.run.bounds(), self.run.storage())
            .map_err(kernel_stop)?;
        if occurrences <= Integer::from(self.run.bounds().limits().value_occurrences) {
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
                limit: self.run.bounds().limits().value_occurrences,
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
                    self.next_node();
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
                    let payload_copy = payload_type
                        .checked_copy(self.run.bounds(), self.run.storage())
                        .map_err(kernel_stop)?;
                    let built = match payload {
                        None => OptionValue::construct(
                            payload_copy,
                            None,
                            self.run.bounds(),
                            self.run.storage(),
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
                                payload_copy,
                                Some(payload),
                                self.run.bounds(),
                                self.run.storage(),
                            )
                        }
                    };
                    values.push(completed(built)?);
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
                    values.push(completed(from_admitted_slots(
                        key,
                        slots,
                        self.run.bounds(),
                        self.run.storage(),
                    ))?);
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
                    values.push(completed(UnionValue::construct_admitted(
                        member.clone(),
                        payload,
                        self.run.bounds(),
                        self.run.storage(),
                    ))?);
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
                    match form(declared, elements, self.run.bounds(), self.run.storage()) {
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
                        Outcome::Completed(_) | Outcome::Stopped(Stop::Semantic(_)) => {
                            return Err(self.wrong(parameter))
                        }
                        Outcome::Stopped(stop) => return Err(kernel_stop(stop)),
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
                let number = self.integer(parameter, value)?;
                values.push(Value::Integer(number));
            }
            // The declared domain of an Integer or Rational leaf is compared
            // under the caller's magnitude bound B (FR-277), never
            // unbounded. An argument's root leaf is decided by supplied
            // admission, which stops an operand over B on its charged value
            // visit; a leaf inside a record or tuple is compared here.
            (ValueType::Int(interval), _) => {
                let number = self.integer(parameter, value)?;
                if self.position != 0 {
                    let bits = self.run.numeric_magnitude_bits();
                    let inside =
                        interval.try_contains_bounded(&number, bits, self.run.bounds().cancel());
                    let inside = inside.map_err(|failure| self.numeric_stop(parameter, failure))?;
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
                    self.run.bounds(),
                    self.run.storage(),
                );
                let rational = self.built(parameter, rational)?;
                if self.position != 0 {
                    let bits = self.run.numeric_magnitude_bits();
                    let inside =
                        domain.try_contains_bounded(&rational, bits, self.run.bounds().cancel());
                    let inside = inside.map_err(|failure| self.numeric_stop(parameter, failure))?;
                    if !inside {
                        return Err(self.wrong(parameter));
                    }
                }
                values.push(Value::Rational(rational));
            }
            (ValueType::Decimal(decimal_type), WitnessValue::Decimal { coefficient, scale }) => {
                let scale = scale_of(scale).ok_or_else(|| self.wrong(parameter))?;
                let (bounds, storage) = (self.run.bounds(), self.run.storage());
                let decimal = coefficient
                    .checked_copy(bounds, storage)
                    .and_then(|coefficient| {
                        Decimal::from_coefficient(coefficient, scale, bounds, storage)
                    });
                let decimal = self.built(parameter, decimal)?;
                let inside =
                    decimal_type.try_contains(&decimal, self.run.bounds(), self.run.storage());
                if !self.built(parameter, inside)? {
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
                let bound =
                    Timestamp::from_canonical_text(text, self.run.bounds(), self.run.storage())
                        .map_err(|stop| match stop {
                            Stop::Semantic(SemanticStop::Construction(refusal)) => {
                                native_payload(parameter, refusal)
                            }
                            stop => kernel_stop(stop),
                        })?;
                values.push(Value::Timestamp(bound));
            }
            // A String is any Unicode scalar sequence, kept exactly: no payload
            // refusal exists (FR-056). It fits only a String slot.
            (ValueType::String, WitnessValue::String(text)) => {
                let string = Value::string(text, self.run.bounds(), self.run.storage())
                    .map_err(kernel_stop)?;
                values.push(string);
            }
            (ValueType::Text(text_type), WitnessValue::Text(text)) => {
                let payload =
                    TextPayload::construct(text, None, self.run.bounds(), self.run.storage());
                let payload = self.built(parameter, payload)?;
                match admit_text(&payload, text_type, self.run.bounds(), self.run.storage()) {
                    Outcome::Completed(admitted) => values.push(Value::Text(admitted)),
                    Outcome::Stopped(Stop::Semantic(_)) => return Err(self.wrong(parameter)),
                    Outcome::Stopped(stop) => return Err(kernel_stop(stop)),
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
                let mut index = None;
                for (at, candidate) in self.enums.iter().enumerate() {
                    if candidate.key == *declaration
                        && declares_shape(candidate, shape, self.run.bounds(), self.run.storage())
                            .map_err(kernel_stop)?
                    {
                        index = Some(at);
                        break;
                    }
                }
                let index = index.ok_or_else(|| self.wrong(parameter))?;
                self.charge(parameter, SuppliedEvent::DescriptorQuery)?;
                let owner = self.enums.get(index).ok_or_else(|| self.wrong(parameter))?;
                if !owner.members.contains(member) {
                    return Err(self.wrong(parameter));
                }
                let (bounds, storage) = (self.run.bounds(), self.run.storage());
                let variant = mint_variant_id(owner.key.clone(), member, bounds, storage);
                let variant = self.built(parameter, variant)?;
                let rank = shape.checked_rank(&variant, self.run.bounds(), self.run.storage());
                let rank = self
                    .built(parameter, rank)?
                    .ok_or_else(|| self.wrong(parameter))?;
                let member =
                    EnumMember::construct(variant, rank, self.run.bounds(), self.run.storage());
                values.push(Value::Enum(self.built(parameter, member)?));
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
                let required = self.model.universe(
                    object_type.clone(),
                    self.run.bounds(),
                    self.run.storage(),
                )?;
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
                let conforms = self.types.conforms(
                    &supplied_type,
                    object_type,
                    self.run.bounds(),
                    self.run.storage(),
                );
                if !self.built(parameter, conforms)? {
                    return Err(self.wrong(parameter));
                }
                let identity = core::str::from_utf8(identity).map_err(|_| self.wrong(parameter))?;
                let (bounds, storage) = (self.run.bounds(), self.run.storage());
                let reference =
                    ObjectId::construct(identity.to_owned(), bounds, storage).and_then(|object| {
                        ObjectReference::construct(
                            universe.clone(),
                            supplied_type,
                            object,
                            bounds,
                            storage,
                        )
                    });
                let reference = self.built(parameter, reference)?;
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
                let conforms =
                    types.composite_conforms(&key, slot_key, self.run.bounds(), self.run.storage());
                if !self.built(parameter, conforms)? {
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
                    .composite(key, self.run.bounds(), self.run.storage())
                    .map_err(kernel_stop)?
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
                    .union_member_named(slot_key, member, self.run.bounds(), self.run.storage())
                    .map_err(kernel_stop)?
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
    /// against the request's `scale_expansion` limit first.
    fn magnitude(
        &self,
        parameter: usize,
        magnitude: &QuantityMagnitude,
    ) -> Result<Rational, Stopped> {
        match magnitude {
            QuantityMagnitude::Rational {
                numerator,
                denominator,
            } => {
                let rational = Rational::from_parts(
                    numerator,
                    denominator,
                    self.run.bounds(),
                    self.run.storage(),
                );
                self.built(parameter, rational)
            }
            // The power of ten is expanded under the run's `scale_expansion`
            // bound: the kernel stops a scale beyond it before expanding.
            QuantityMagnitude::Decimal { coefficient, scale } => {
                let exponent = scale.to_u64().ok_or_else(|| self.wrong(parameter))?;
                let (bounds, storage) = (self.run.bounds(), self.run.storage());
                let rational = Integer::power_of_ten(exponent, bounds, storage)
                    .and_then(|power| Rational::from_parts(coefficient, &power, bounds, storage));
                self.built(parameter, rational)
            }
        }
    }
}
